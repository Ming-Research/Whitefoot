import Whitefoot.DescribeProof.Forms.Edges

/-!
# The phases an atomic statement has edges at (part L8, #2123)

An atomic statement moves no part of a value (`whole_atomic`), so it has no edge
at the phase after a part move (`no_second`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the acts `symEdgesOf` gives.
-/

namespace Kernel

namespace DescribeProof.Opening

/-- An atomic statement moves no part of a value. -/
theorem whole_atomic {scope : List (String × String)} {s : Tree} (kind : s.prod = "atomic_stmt") :
    partMove? scope s = none := by
  simp [partMove?, endedOwners, rowExprs, kind]

/-- An atomic statement has no edge at the phase after a part move, since it moves
none. -/
theorem no_second {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {pt : SourcePt} {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (kind : s0.stmt.prod = "atomic_stmt")
    (phase : pt.phase = 11) : symEdgesOf prm sp src f pt = [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at stands phase
  subst phase
  have listed : listStage? prm src f.name s0.stmt 11 = none := by simp [listStage?, kind]
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have early11 : (leavePhase 0 ≤ 11) = False := eq_false (by decide)
  simp only [symEdgesOf, stands, listed, whole_atomic kind, stmtEdges, early11, test, kind,
    Option.getD_none, ↓reduceIte]

end DescribeProof.Opening

end Kernel
