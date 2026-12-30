import Fixtures.ParallelLaws
import Whitefoot.StateProof.JudgedViews
import Whitefoot.QueryAnswers
import Fixtures.ProgramSource

namespace ReadingExample
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

abbrev pair := ParallelLaws.pair
abbrev echo := ParallelLaws.echo
abbrev times := ParallelLaws.times
abbrev enriched := ParallelLaws.enriched
abbrev alternateState := ParallelLaws.alternateState
#guard [pair,echo,times].all fun src => (readParallel given src).toOption.any alternateState
#guard (readParallel given times).toOption.any enriched

/-- No choice of type projection could recover the old, raw-only conclusion. -/
theorem badOccurrence {σ : StateSetting} {st : State σ} {r : String} {args : List String}
    {o : Occurrence} (different : o.ctx.itvs ≠ o.consts.map constItv) :
    ¬ ∃ ownTy, readOccurrence ownTy st r args = some o := by
  rintro ⟨_, h⟩
  exact different (readOccurrence_spec h).2.2.2.2.2.2


def intervalControls (r : Parallel) : Bool := Id.run do
  let st := ({} : State r.input.chapterSetting).addNode "x" (.val .own) (.owned Ty.u64)
  let lit := st.addNode "k" (.val (.lit (.int 64 false 3))) (.owned Ty.u64)
  let ver := st.addNode "v" (.ver .base) (.owned Ty.u64)
  let absurdState := st.addFact "false" [] (.rel (.cmp .lt (tK 1) (tK 0))) .branch
  let bounds := fun (s : State r.input.chapterSetting) op x =>
    match r.params.rowReading s op [x,x] with
    | some (.occurrence _ _ occ) => occ.ctx.itvs
    | _ => []
  let some raw := readOccurrence MT.ownedTy? st "*" ["x","x"] | return false
  let actual := bounds st "*" "x"
  return raw.ctx.itvs == [none,none] && actual == (withIntervals st ["x","x"] raw).ctx.itvs &&
    actual != [some ⟨0,0⟩,some ⟨0,0⟩] && bounds lit "*" "k" == [some ⟨3,3⟩,some ⟨3,3⟩] &&
    bounds st "+" "x" == [none,none] && bounds absurdState "*" "x" == [none,none] &&
    ver.WellFormed && !ver.isVal "v" && bounds ver "*" "v" == actual
#guard (readParallel given pair).toOption.any intervalControls
end ReadingExample
