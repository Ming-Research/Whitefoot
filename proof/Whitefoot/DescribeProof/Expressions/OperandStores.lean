module

public import Whitefoot.DescribeProof.Expressions.AfterTaken
public import Whitefoot.DescribeProof.Expressions.ReadsFound
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Expressions.SelectedTypes
public import Whitefoot.OwnProofs.EventStores

/-!
# What the stores of one operand's walk agree on

The row stands at one store where an operand begins and at another where both places
of an exchange are found, and an arrival is beside each. The arrivals lose whole roots
alone. So the tags above a place still there are the same in all four stores
(`tags_left`), and each root has one type in the two stores of the row (`refs_alike`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Writes SelectedTypes

variable {s u u' a e : Store} {p : Place}

/-- A place above one that holds an owned value holds one. -/
theorem owned_over {d : Place} (over : d.covers p = true) {w : Owned} (there : ownedAt s p = some w) :
    ∃ z, ownedAt s d = some z := by
  obtain ⟨root, rest, path⟩ := StateProof.covers_iff.1 over
  obtain ⟨r, q⟩ := p
  obtain ⟨r', q'⟩ := d
  dsimp only at root path
  subst root path
  obtain ⟨z, at_, _⟩ := Option.bind_eq_some_iff.1 ((ownedAt_suffix s ⟨r, q'⟩ rest).symm.trans there)
  exact ⟨z, at_⟩

/-- The tags of `u` above a place are those of `u'`, where `u` and `u'` agree on tags with
`a` and `e`, and `e` is `a` but for whole roots. -/
theorem tags_left
    (here : ∀ d x y, u.get? d = some (.owned x) → a.get? d = some (.owned y) → x.tag? = y.tag?)
    (left : Emptied a e)
    (there : ∀ d x y, u'.get? d = some (.owned x) → e.get? d = some (.owned y) → x.tag? = y.tag?) {x y : Owned}
    (now : u'.get? p = some (.owned x)) (still : e.get? p = some (.owned y)) : TagsAbove u u' p := by
  intro d n over is
  obtain ⟨w, at_, tag⟩ := Option.bind_eq_some_iff.1 (show (ownedAt u d).bind Owned.tag? = some n from is)
  obtain ⟨z, now⟩ := owned_over over (owned_of_get now)
  obtain ⟨z', still⟩ := owned_over over (owned_of_get still)
  have before : ownedAt a d = some z' := (owned_emptied left (owned_root still)).symm.trans still
  show (ownedAt u' d).bind Owned.tag? = some n
  rw [now, Option.bind_some, there d z z' (ownedAt_get now) (ownedAt_get still),
    ← here d w z' (ownedAt_get at_) (ownedAt_get before)]
  exact tag

/-- A root of the row's store either is as it was or holds no reference at either time. -/
theorem refs_alike (here : KeepsComplete u a) (left : Emptied a e)
    (stays : ∀ r h, a.root? r = some h → (∀ z, h ≠ .owned (.int 64 false z)) → e.root? r = some h)
    (there : KeepsComplete u' e) (R : Root) :
    u'.root? R = u.root? R ∨ EventCut.NoRef (u'.root? R) ∧ EventCut.NoRef (u.root? R) := by
  by_cases first : ∃ q ks, u.root? R = some (.ref q ks)
  · obtain ⟨q, ks, first⟩ := first
    have one : a.root? R = some (.ref q ks) := here.kept ⟨R, []⟩ _ first rfl
    have two : e.root? R = some (.ref q ks) := stays R _ one fun z eq => by cases eq
    exact .inl ((there.references R _ two rfl).trans first.symm)
  by_cases second : ∃ q ks, u'.root? R = some (.ref q ks)
  · obtain ⟨q, ks, second⟩ := second
    have last : e.root? R = some (.ref q ks) := there.kept ⟨R, []⟩ _ second rfl
    rcases left.roots R with same | gone
    · exact absurd ⟨q, ks, here.references R _ (same.symm.trans last) rfl⟩ first
    · rw [gone] at last
      cases last
  · exact .inr ⟨fun q ks eq => second ⟨q, ks, eq⟩, fun q ks eq => first ⟨q, ks, eq⟩⟩

/-- So the frames give the roots of the two stores the same types. -/
theorem types_alike {P Ty : Type} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {frames : List (Frame P)}
    (here : KeepsComplete u a) (left : Emptied a e)
    (stays : ∀ r h, a.root? r = some h → (∀ z, h ≠ .owned (.int 64 false z)) → e.root? r = some h)
    (there : KeepsComplete u' e) : stackRootTy prog nodeOf frames u' = stackRootTy prog nodeOf frames u :=
  EventCut.types_apart (refs_alike here left stays there)

end DescribeProof
end Kernel
