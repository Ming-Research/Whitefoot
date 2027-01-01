module

public import Whitefoot.DescribeProof.SavedPlaces.CaptureType
public import Whitefoot.DescribeProof.SavedPlaces.Part
public import Whitefoot.DescribeProof.HeldReferences.Typed
public import Whitefoot.StateProof.Header.Windows
public import Whitefoot.StateProof.Header.WrittenPlaces

/-!
# The store's walk of a new reference's path [REF-1]

A new reference is formed by a walk in the store from a place already held. A walk of a
typed value goes through no map (`StateLaws.parts_unmapped`), so each index it takes is
of a sequence that is long enough.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderPlaces StateProof.NamedPlaces StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}

/-! ## Walks go through sequences -/

theorem walk_clear (laws : StateLaws σ) {idx : String → Option Int} : ∀ (path : SPath) (w : Owned) (ty el : σ.Ty)
    (q : Path), σ.typed w ty = true → walkPath σ idx w ty path = some (q, el) → w.unmapped q = true
  | [], w, ty, el, q, _, walk => by
    rw [walkPath] at walk
    cases walk
    exact unmapped_nil w
  | s :: path, w, ty, el, q, typed, walk => by
    obtain ⟨o, tp, e, step, part, rest⟩ := Writes.walk_uncons walk
    have clear := step_clear laws typed part
    rcases rest with ⟨c, r, at_, more, rfl⟩ | ⟨_, rfl, _⟩
    · have one : walkPath σ idx w ty [s] = some (tp, e) := by
        rw [ReferencesSelect.walk_cons, step, Option.bind_some, part, Option.bind_some]
        simp only [at_, walkPath, Option.map_some, List.append_nil]
      exact clear_join clear at_ (walk_clear laws path c e el r (laws.parts idx w ty [s] tp e c typed one at_) more)
    · exact clear

/-! ## The walk in the store -/

private theorem under_part (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {z p : Place} {el : σ.Ty}
    {tail : SPath}
    (sel : (if tail.isEmpty then some z else (ownedAt s z).bind fun w => (walkPath σ idx w el tail).bind fun x =>
      some (⟨z.root, z.path ++ x.1⟩ : Place)) = some p)
    (there : ∃ w, ownedAt s z = some w ∧ σ.typed w el = true) :
    ∃ r e, p = z.below r ∧ pathTy σ el tail = some e ∧ (r, e) ∈ wildParts σ false (ownedAt s z) el tail ∧
      Stands (ownedAt s z) r := by
  obtain ⟨w, at_, typed⟩ := there
  cases empty : tail.isEmpty with
  | true =>
    rw [empty, ite_eq_left rfl] at sel
    obtain rfl := Option.some.inj sel
    obtain rfl := List.isEmpty_iff.1 empty
    exact ⟨[], el, (PlacesSeen.below_nil z).symm, rfl, by simp [wildParts], stands_nil _⟩
  | false =>
    rw [empty, ite_eq_right Bool.false_ne_true, at_, Option.bind_some] at sel
    obtain ⟨⟨r, e⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 sel
    obtain rfl := Option.some.inj eq
    obtain ⟨along, stands⟩ := walk_named walk (walk_clear laws tail w el e r typed walk)
    rw [at_]
    exact ⟨r, e, rfl, Writes.walk_type walk, along, stands⟩

/-- How a path below a held reference starts: at the place held, or with the offset
of one of the elements of a run. -/
abbrev StartsAt (g : Held) (way : SPath) : Prop :=
  match g with
  | .range .. => ∃ i, way = [.index i]
  | _ => way = []

/-- The type of the places held, of a reference to values of a type. -/
abbrev heldType (σ : StateSetting) (ty : σ.Ty) (g : Held) : Option σ.Ty :=
  match g with
  | .range .. => σ.element ty
  | _ => some ty

/-- The place a path selects through a reference is one below a place held, along
the rest of the path. -/
theorem store_part (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {ty0 : σ.Ty} {g : Held} {path : SPath}
    {p : Place} (sel : selectedPlace σ s idx ty0 g path = some p) (there : ReferentThere σ s ty0 g) :
    ∃ p0 ∈ heldPlaces g, ∃ way rest r el e, p = p0.below r ∧ path = way ++ rest ∧ StartsAt g way ∧
      heldType σ ty0 g = some el ∧ pathTy σ ty0 way = some el ∧ pathTy σ ty0 path = some e ∧
      (r, e) ∈ wildParts σ false (ownedAt s p0) el rest ∧ Stands (ownedAt s p0) r := by
  obtain ⟨w, cap, there⟩ := there
  cases g with
  | owned x => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref z ks =>
    have at_ : ownedAt s z = some w := cap
    obtain ⟨r, e, eq, type, along, stands⟩ := under_part laws (tail := path) (z := z) (p := p) sel
      ⟨w, at_, (Bool.and_eq_true_iff.1 there).2⟩
    exact ⟨z, List.mem_singleton.2 rfl, [], path, r, ty0, e, eq, rfl, rfl, rfl, rfl, type, along, stands⟩
  | range b es ks =>
    obtain ⟨_, _, el, element, each⟩ := there
    cases path with
    | nil => exact nomatch (show (none : Option Place) = some p from sel)
    | cons st rest =>
      cases st with
      | field f => exact nomatch (show (none : Option Place) = some p from sel)
      | payload vn f => exact nomatch (show (none : Option Place) = some p from sel)
      | index i =>
        obtain ⟨z, _, sel⟩ := Option.bind_eq_some_iff.1 (show (idx i).bind _ = some p from sel)
        obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
        obtain ⟨el', element', sel⟩ := Option.bind_eq_some_iff.1 sel
        obtain rfl := Option.some.inj (element.symm.trans element')
        cases slot : es[z.toNat]? with
        | none =>
          simp only [derefStep, slot, Option.map_none] at sel
          cases sel
        | some p0 =>
          simp only [derefStep, slot, Option.map_some] at sel
          obtain ⟨c, at_, typed⟩ := each p0 (List.mem_of_getElem? slot)
          obtain ⟨r, e, eq, type, along, stands⟩ := under_part laws (tail := rest) (z := p0) (p := p) sel
            ⟨c, at_, (Bool.and_eq_true_iff.1 typed).2⟩
          refine ⟨p0, List.mem_of_getElem? slot, [.index i], rest, r, el, e, eq, rfl,
            (show ∃ j, [SStep.index i] = [.index j] from ⟨i, rfl⟩), element, ?_, ?_, along, stands⟩
          · show (σ.element ty0).bind _ = some el
            rw [element]
            rfl
          · show (σ.element ty0).bind _ = some e
            rw [element]
            exact type

/-! ## The walk in the version -/

end Kernel.DescribeProof.SavedPlaces
