import Whitefoot.DescribeProof.OwnWriteApart
import Whitefoot.EntryReturnStatements

/-!
# Separation for continuation writes to ordinary bindings
-/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.UnderRow FormalsApart OwnWriteApart

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}

theorem nonwriting_apart {act : Act σ} (no : act.writes = false) :
    WriteBackApart st v a act := by
  cases act <;> first | exact True.intro | cases no

/-- Both consumption and assignment use the placement at the given
continuation cut. Neither requires a value to have been put there. -/
theorem binding_writeback {R : Reader} {w : Witness R} {src : SourceProgram}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat}
    {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    {state : State (R.setting src)} {atCut : ArrivalAt (R.setting src)}
    (reach : ParametersReach R w src m prior s f body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (placed : RootsPlaced R src m prior s f atCut) (laws : StateLaws (R.setting src))
    (cov : CoversUnder (R.setting src) state atCut v) (rooted : state.formalsRooted = true)
    {r : String} (ordinary : state.formal? r = none) (binding : referentBinding r = none)
    (path : SPath) (kind : WriteKind) (ver : String) :
    WriteBackApart state v atCut (.write r path kind ver) := by
  have here := value_place placed binding
  refine ordinary_writeback laws cov rooted ordinary here ?_ path kind ver
  intro other ne q found
  cases ref : referentBinding other with
  | none =>
    rw [value_place placed ref] at found
    cases found
    exact fun same => ne (Root.binding.inj same).2
  | some name => exact value_state reach outside placed binding ref here found

end Kernel.DescribeProof.Returns
