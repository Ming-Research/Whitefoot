module

public import Whitefoot.StateProof.Header.NamedPlaces
public import Whitefoot.StateProof.Header.SavedNames

/-! # Common locations of a held value at a header [REF-1, STATE-5]

The location of an incoming target is fixed by the header summary.
Its paths in the given contents are compared before an arrival is chosen.
-/

@[expose] public section

namespace Kernel.StateProof.SavedInput

open HeaderSummary NamedPlaces

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {r : String} {ls : List HeaderLoc} {l : HeaderLoc}

/-- The cover judgment of the input and uniqueness by root together pick
the very location selected at the header. -/
theorem takes_location (ok : HeaderFormed h E nexts) (describes : h.describesInput I = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) {ver : String} (hv : I.rootVer r = some ver)
    {d : HeaderLoc} (hd : d ∈ I.allLocations ver) (root : d.root = l.root) :
    l.takesIn d = true := by
  have check := List.all_eq_true.1 describes (r, ls) hr
  dsimp only at check
  rw [hv, Option.any_some, Bool.and_eq_true] at check
  obtain ⟨other, mem, takes⟩ := List.any_eq_true.1 (List.all_eq_true.1 check.2 d hd)
  have same : other.root = d.root := by
    unfold HeaderLoc.takesIn at takes
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at takes
    exact takes.1.1
  rw [← SavedPaths.one_location ok hr mem hl (same.trans root)]
  exact takes

/-- The type at a held place is the element type for a run and the
referent type for a single place. -/
def placeType (σ : StateSetting) (refTy : Option σ.Ty) (g : Held) : Option σ.Ty :=
  match g with
  | .range .. => (refTy.bind σ.referent).bind σ.element
  | _ => refTy.bind σ.referent

/-- Each place held has one location, one path and one sequence of steps
below a prefix in all the given contents, which have the same tags above
the place. A projected root uses the slots
of its entry capture. No intermediate reference has to be live here. -/
def NamesHeld (σ : StateSetting) (locs : List HeaderLoc) (root : String) (projection : Option String)
    (base : Option Place) (parent : Option Held) (ty refTy : Option σ.Ty) (g : Held)
    (contents : List (Option Owned)) : Prop :=
  ∀ p ∈ heldPlaces g, ∃ d ∈ locs, d.root = root ∧
    d.mode.isSome = (match g with | .range .. => true | _ => false) ∧
    ∃ q T t el, RangeSource.versionPath ⟨root, "", projection, []⟩ base parent p = some q ∧
      ty = some t ∧ placeType σ refTy g = some el ∧ TagsAgree contents q ∧
      ∀ c ∈ contents, ∃ w, c = some w ∧ Named σ d projection.isSome w t T el q

end Kernel.StateProof.SavedInput
