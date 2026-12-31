module

public import Whitefoot.DescribeProof.ReferentVersions.Values
public import Whitefoot.StateProof.CallWrites.Observed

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

end Kernel.ReferentVersions
