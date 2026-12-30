import Whitefoot.ReadProgram.Parallel
import Whitefoot.StateProof.JudgedViews
import Whitefoot.QueryAnswers
import Fixtures.ProgramSource

namespace ReadingExample
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

def pair := bundle "fn main() -> result: unit pure {\n  let x = 1_u64;\n  let y = 2_u64;\n  return unit;\n}\n"
def times := bundle "fn main() -> result: unit pure {\n  for (\n    i in 2_u64..4_u64\n  ) {\n    let x = i * i;\n    let y = i;\n  }\n  return unit;\n}\n"
def echo := bundle "fn echo(x: u64) -> result: u64 pure {\n  return x;\n}\n\nfn main() -> result: unit pure {\n  let a = 1_u64;\n  let b = echo(x: a);\n  let c = echo(x: a);\n  return unit;\n}\n"

def enriched (r : Parallel) : Bool := Id.run do
  let code := r.symbolic
  let states := statesOf code ObligationProblem.derives
  for (_, i) in code.table do
    for (p, acts) in i.edges do
      if let some st := states.lookup p then
        for (a, k) in acts.zipIdx do
          if let .row _ op args _ := a then
            let before := st.applyAll (acts.take k)
            if let some (.occurrence _ _ occ) := r.params.rowReading before op args then
              if occ.op == .mul && occ.ctx.itvs.all Option.isSome && occ.consts.all Option.isNone && args.length == 2 then
                return true
  return false
def alternateState (r : Parallel) : Bool :=
  let s := ({} : State r.input.chapterSetting).addNode "x" (.val .own) (.owned Ty.u64)
  match r.params.rowReading s "*" ["x","x"] with
  | some (.occurrence _ _ o) =>
    s.WellFormed && o.consts == [none,none] && o.ctx.itvs.length == 2 && o.ctx.itvs.all Option.isSome
  | _ => false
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
