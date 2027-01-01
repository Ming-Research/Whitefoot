module

public import Whitefoot.DescribeProof.SavedPlaces.StoreView
public import Whitefoot.StateProof.PlacesSeen
public import Whitefoot.StateProof.Fits
public import Whitefoot.DescribeProof.SavedPlaces.Captures
public import Whitefoot.DescribeProof.HeldReferences.Settle
public import Whitefoot.StateProof.Header.HeadsAbove

/-!
# The version and the store above a saved place [REF-4]

The store uses physical addresses. A projected parameter starts instead
with an index into its entry capture. Above a place formed in the store the
two contents have values of the same kinds (`tagsAlike`), so the steps read
in one of them name the place in the other.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.NamedPlaces StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root ev : String}

/-- Finding a value bounds every index along an aggregate path. A
sparse map would instead return a default even for an absent key. -/
theorem stands_of_present {o : Option Owned} {path : Path}
    (clear : ∀ w, o = some w → w.unmapped path = true)
    (present : (o.bind (·.at? path)).isSome = true) : Stands o path := by
  intro r i s eq
  cases o with
  | none => cases present
  | some w =>
    have noMap := unmapped_iff.1 (clear w rfl) r (i :: s) eq (List.cons_ne_nil _ _)
    rw [Option.bind_some, eq, rel_at?_append] at present
    rw [Option.bind_some]
    cases part : w.at? r with
    | none => rw [part] at present; cases present
    | some u =>
      rw [part, Option.bind_some] at present
      cases u with
      | keyed m => exact absurd part (noMap m)
      | agg hp t ps =>
        refine ⟨hp, t, ps, rfl, ?_⟩
        rw [Owned.at?] at present
        cases get : ps.get? i with
        | none => rw [get] at present; cases present
        | some y => exact get?_lt ps i y get
      | _ => cases present

/-- What the check of the tags says of a path in the two contents of a root. -/
theorem kinds_alike (laws : StateLaws σ) (cover : CoversUnder σ S a v) (ver : S.rootVer root = some ev) {g : Held}
    (alike : tagsAlike σ S v a root (some g) = true) {p : Place} (mem : p ∈ heldPlaces g) {q : Path}
    (lands : LandsFrom (S.projectionOf root) (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p q) :
    KindsKept (ownedOf (rootContent S a root)) (contentValue (evalAll σ v S) ev) q := by
  cases formal : S.formal? root with
  | none =>
    rw [ordinary_content cover ver formal]
    exact .refl _ _
  | some d =>
    unfold tagsAlike at alike
    dsimp only at alike
    rw [formal, ver] at alike
    simp only [Option.isNone_some, Bool.false_or, Option.bind_some] at alike
    have one := List.all_eq_true.1 alike p (List.mem_flatMap.2 ⟨g, List.mem_cons_self, mem⟩)
    have path := path_of_lands (src := ⟨root, "", S.projectionOf root, []⟩) (capture_apart laws cover ver) lands
    rw [path, Option.all_some] at one
    intro r i s eq
    have at_ := List.all_eq_true.1 one r.length (List.mem_range.2 (by rw [eq]; simp))
    rw [eq, List.take_left] at at_
    exact of_decide_eq_true at_

/-- The version and the store have a value of the same kinds above a place the check names. -/
theorem agree_of {store version : Option Owned} {q : Path} (stored : store.isSome = true) (whole : version.isSome = true)
    (same : KindsKept store version q) : ∀ c ∈ [version, store], c.isSome = true ∧ KindsKept store c q := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨whole, same⟩
  · rw [List.mem_singleton.1 hc]
    exact ⟨stored, .refl _ _⟩

end Kernel.DescribeProof.SavedPlaces
