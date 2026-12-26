import Whitefoot.SafetyPremises

/-!
# What a function's row holds apart is apart at each machine

`comparedApart` compares the arguments of a call in the store the call is made
in. Where a function takes from a window and then writes through another
parameter, the window's part names another slot than at the entry, so that
comparison says nothing of it. The answer of the function's row (`rowApart`) is
an answer of the state's, and `ProvesHolds` says that it holds in the store of
the machine that stands at the node: the places are those the two paths name
there.
-/

namespace Kernel
namespace StateProof
namespace RowApartNow

/-- Two paths that the row and the contract of a running frame's function hold
apart are apart in the machine's store, with the values the frame's symbols
have there. -/
theorem apart_now {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    (own : OwnershipPremises w src env) (free : RaceFreeRuns (R.code src) env) {m : Machine SourcePt}
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {k j : Nat} {fn : Fn R.BodyTy R.Clause}
    (run : RunningFrame (R.code src) env m s st f) (node : w.nodeOf f.point = some (k, j))
    (inside : k < (R.bodies src).length) (named : (R.functions src).fn? (w.views.name k) = some fn)
    {p q : RPlace R.BodyTy}
    (apart : rowApart fn.boundary (R.nodeStates src (w.views.name k) (w.views.node k j)) p q = true) :
    (Query.apart p q).holds (R.cells src) (w.ownVal m f) m.store f.act = true :=
  own.holds free m s st f k j run node _ (KeyVals.refl _) (.apart p q)
    ((own.views.agree.answers k fn inside named j (.apart p q)).trans apart)

/-- So a place at or above one that `q` selects covers no place `p` selects,
nor the run `p` selects elements of, which it may select none of. -/
theorem write_apart_now {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {store : Store}
    {act : ActId} {p q : RPlace T} (h : (Query.apart p q).holds tc val store act = true) {x y : Sel}
    (left : concretize tc val store act p = some x) (right : concretize tc val store act q = some y) :
    ∀ b ∈ y.places, (∀ a ∈ x.places, a.overlaps b = false) ∧ x.base?.any b.covers = false := by
  intro b hb
  simp only [Query.holds, left, right, Option.map_some, Option.getD_some, Option.bind_some, Bool.and_eq_true] at h
  obtain ⟨⟨places, _⟩, base⟩ := h
  refine ⟨fun a ha => ?_, ?_⟩
  · have at_ := List.all_eq_true.mp (List.all_eq_true.mp places a (Sel.places_reach ha)) b (Sel.places_reach hb)
    simpa using at_
  · have at_ := List.all_eq_true.mp base b (Sel.places_reach hb)
    simpa using at_

end RowApartNow
end StateProof
end Kernel
