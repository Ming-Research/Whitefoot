import Fixtures.MemberCopies
import Whitefoot.CallProof.WriteTransport

/-! # Ordered edges and covering writes of the member schedules [PAR-1] -/

namespace MemberProbe.CopyCases

open Kernel Kernel.CallProof

example {steps : List Turn} {pick : Nat → Nat → Nat}
    {c : Started SiteCode} (record : traceOf c pick fuel (Machine.start c) = some steps) :
    RunTo c taking.unordered (machines (Machine.start c) steps) steps.length :=
  recordedRun record

example {ms : Nat → Machine SourcePt} {j t n : Nat} {y : StrandId} {a : Access}
    (checked : checkWriters ms j t n y a = true) : CoverWriters ms j t n y a :=
  checkWriters_sound checked

end MemberProbe.CopyCases
