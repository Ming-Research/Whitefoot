import Whitefoot.SafetyProof.MemberJudgments
import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.ObligationProblem.DerivesProof
import Whitefoot.StateProof.JudgedViews

namespace Probe.MemberSelection
open Kernel Kernel.MemberEntry Kernel.CallProof Kernel.ReadProgram

/-- Permission is taken from the history that installed this member. -/
theorem fromBirth {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues w src start received run L)
    {given : ReadProgram.Given} {r : Parallel} (read : readParallel given src = .ok r) (complete : r.unread = [])
    (same : (R.started src start received).code = r.code)
    (agreement : (R.views src g.point).permits (R.judges src) = (r.views g.point).permits r.judges) :
    ∃ s f m, Indexed r.code g.point s k.index f m ∧
      ((∀ pos n, (pos, n) ∈ (context r.code s f m).nodes → n.prod ≠ "psuffix") ∨
        m.owesNothing r.code.base.params r.code.base.source f
          (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])) = true) := by
  obtain ⟨s,f,m,h⟩ := atBirth values read complete same agreement
  refine ⟨s,f,m,h.indexed,?_⟩
  rcases h.judged with syntaxOk | checked
  · exact .inl fun _ _ node => MemberCtx.noSuffix syntaxOk.2 node
  · exact .inr checked

variable {σ : StateSetting} {st : State σ} {root i : String} {path : SPath}
  {z n : Int} {obj : Owned} {ty : σ.Ty} {view : State σ} {term baseTerm : Term}

theorem direct {lo : String} {mode : RangeMode} (laws : StateLaws σ)
    (ok : judgeRange rowDerives st root path (.interval mode lo i none) = [])
    (len : st.lengthAt ⟨.root root, path⟩ = some (view, term))
    (measure : σ.measure ty "len" obj = some n)
    (input : SoloMember.MeasuredInput view baseTerm ty obj i z)
    (kind : fixedLen σ ty baseTerm = some term ∨ term = .measure baseTerm "len")
    (valid : SoloMember.Instances (view.bindOperand "the upper endpoint" "the upper endpoint's version" i).1) : z ≤ n :=
  SoloMember.directUpper laws ok len measure input kind valid

theorem page (laws : StateLaws σ) (ok : judgeRange rowDerives st root path (.page i) = [])
    (base : st.bindMeasured ⟨.root root, path⟩ MeasureCell.pageCount.name = some (view, term, ty))
    (measure : σ.measure ty MeasureCell.pageCount.name obj = some n)
    (input : SoloMember.MeasuredInput view term ty obj i z)
    (valid : SoloMember.Instances (view.bindOperand "the page" "the page's version" i).1) : z < n :=
  SoloMember.pageBelow laws ok base measure input valid

theorem segment (laws : StateLaws σ) (ok : judgeRange rowDerives st root path (.segment i) = [])
    (len : st.lengthAt ⟨.root root, path⟩ = some (view, term))
    (measure : σ.measure ty "len" obj = some n)
    (input : SoloMember.MeasuredInput view baseTerm ty obj i z)
    (kind : fixedLen σ ty baseTerm = some term ∨ term = .measure baseTerm "len")
    (valid : SoloMember.Instances (view.bindOperand "the segment" "the segment's version" i).1) : z < n :=
  SoloMember.segmentBelow laws ok len measure input kind valid

end Probe.MemberSelection
