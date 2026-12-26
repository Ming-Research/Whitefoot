import Fixtures.OverlapFacts.Program

/-!
# The execution in order is covered

Each arrival of the execution in order is covered by the state its own run
gives. The second member arrives there with `left` 3, and a state that keeps
`left` as it was before the first call is refused.
-/

namespace Kernel.OverlapFacts

/-- The program, its code and its states, for the checks of a run in order. -/
def subject : OverlapStatesProbe.Subject setting :=
  { code := storedCode
    F := { src := storedSource, sym, derives, hist := ValidityDigest.ofTrace, referent := referentBinding }
    states := statesOf sym derives }

#eval show IO Unit from do
  let bad := OverlapStatesProbe.checkOf "the calls that ensure what they write" subject
      (OverlapStatesProbe.member "main" [2] ++ OverlapStatesProbe.member "main" [3]) ++
    OverlapStatesProbe.controlsOf subject
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end Kernel.OverlapFacts
