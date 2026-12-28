import Fixtures.JoinRunLengths
import Whitefoot.DescribeProof.MeasureLocations

/-!
# A part of a run whose parent was joined

Each input of `J` in `JoinRunLengths.lean` binds `p` to a run of `xs`. A
part of `p` taken by a `slice` keeps the condition of each target, and its
targets have the locations of `p`. A `formRange` names `xs` itself, and its
one target has no condition, so no target of `p` is on its path and it has
no location. Both acts are formed, and so is a write through either
reference. The source's code takes the second form only of a binding that
is never bound again (`referentPlaceAt`), so the parent has not been joined.
-/

namespace JoinedLocations

open Kernel RelProbe StateProbe StateCounter JoinRunLengths

private def before : Rx := (first true).applyAll [.read "vp" "p" []]

private def named : Act rx :=
  .formRange "part" "part len" "xs" [] refTy (.interval .contiguous "zero" "va" (some "vp")) (n "va")
private def sliced : Act rx := .slice "part" "part len" "vp" .contiguous "zero" "va" refTy (n "va")
private def direct : Act rx :=
  .formRange "part" "part len" "xs" [] refTy (.interval .contiguous "zero" "va" none) (n "va")

private def counts (act : Act rx) : List Nat :=
  let st := before.perform act
  (st.targetsOf st.nodes.length "part").map fun t => (st.locationsOf t "part").length

private def write : Act rx := .through "part" [.index "zero"] (.value "vn") "xs1"

#guard [named, sliced, direct].all fun act => act.formedIn before && write.formedIn (before.perform act)
#guard counts sliced == [1, 1]
#guard counts direct == [1]
#guard counts named == [1]

/-! A reference one of whose inputs has no known place is not written through. -/

private def unknown : Rx := (join rx "J" start [bindTo start "p" "r1" "va" true, unnamed "s2"]).applyAll
  [.read "vp" "p" []]

#guard (before.placesKnown "vp") && !unknown.placesKnown "vp"
#guard !(Act.through "vp" [.index "zero"] (.value "vn") "xs1").formedIn unknown

-- A run taken of no other reference needs no evidence about its source.
example {σ : StateSetting} {st : State σ} {v : SValuation} {ref : String} {t : RefTarget} {mode : RangeMode}
    {lo hi : String} (cap : t.capture = .interval mode lo hi none) : StateProof.SourceLocated st v ref t := by
  intro needs
  rw [cap] at needs
  rcases needs with h | h <;> cases h

end JoinedLocations
