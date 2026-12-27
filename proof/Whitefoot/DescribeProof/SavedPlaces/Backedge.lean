import Whitefoot.DescribeProof.HeaderParts
import Whitefoot.StateProof.Header.Present
import Whitefoot.StateProof.Header.ReturnedPlaces

/-!
# Places in the version on a further iteration [STATE-5]

When the input version agrees with the store, the overlay has the
same shapes as that input. This includes a root with no listed writes.
The comparison uses coverage of the input only.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderPlaces StateProof.AlikeProof

variable {σ : StateSetting}

theorem shape_node (w : Option Owned) : (w.map Owned.node).map Owned.shape = w.map Owned.shape := by
  cases w with
  | none => rfl
  | some w =>
    cases w <;> simp [Owned.node, Owned.shape, ofList_length]

/-- Alikeness gives the shapes along each path outside the exceptions. -/
theorem shapes_alike {free : Path → Bool} {x z : Owned} {q : Path}
    (same : ownedAlike free z x = true) (fixed : ∀ p, p <+: q → free p = false) : ShapesOn x z q := by
  intro p pre
  rcases ownedAlike_iff.1 same p with ⟨r, above, yes⟩ | eq
  · rw [fixed r (above.trans pre)] at yes
    cases yes
  · rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, ← shape_node, eq, shape_node]

/-- Supply the entering content and compare the overlay with the
store. The freedom to differ below other parameters is explicit. -/
theorem backedge_shapes (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty} {y x : Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some y) {free : Path → Bool}
    (same : ownedAlike free y x = true) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧ ∀ q, (∀ p, p <+: q → free p = false) →
      ShapesOn x (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r)) q := by
  obtain ⟨o, start⟩ := backedge_present laws wf wi kept next part first last typed finish
  have ok := (backedge_listed kept next part first last).1
  have ends := backedge_differs laws wf wi formed kept next cover part first last typed start finish
  exact ⟨o, start, fun _ => shapes_alike (FormsProof.partial_overlay laws ok ends same)⟩

/-- An ordinary root's version is the content of the store, so no
prefix is exempt from the comparison. -/
theorem ordinary_named (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty} {x : Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some x) {q : Path} {l : HeaderLoc} {T : SPath} {el : σ.Ty}
    (n : NamedPlaces.Named σ l (E.projectionOf r).isSome x ty T el q) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧
      NamedPlaces.Named σ l (E.projectionOf r).isSome
        (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r)) ty T el q := by
  obtain ⟨o, start, shapes⟩ := backedge_shapes laws wf wi formed kept next cover part first last typed finish
    (ownedAlike_refl (free := fun _ => false) x)
  exact ⟨o, start, n.of_shapes (shapes q (fun _ _ => rfl))⟩

end Kernel.DescribeProof.SavedPlaces
