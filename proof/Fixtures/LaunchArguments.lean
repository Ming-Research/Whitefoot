import Fixtures.MemberProbe.Programs
import Fixtures.OverlapStates
import Fixtures.InPlaceMoments

/-!
# Reading outer references ahead of a site's calls (#2154)

The two calls in the site use the same reference. The first row reads the
reference for the members. Only the members read through it for the calls.
-/

namespace LaunchArguments

open Kernel

def controls : Option (List Bool) := do
  let p ← MemberProbe.programs.find? (·.name == "two calls that read through a reference")
  let code := p.code
  let ms := OverlapStatesProbe.inOrder code
  return ms.flatMap fun m => (readyOf m).filterMap fun (s, f) => do
    guard (f.point.fn == "f" && (f.point.pos == [2] || f.point.pos == [3]))
    let c ← OverlapStatesProbe.rowControl code m s f
    match c with
    | .goto next =>
      match next.caller with
      | some (.launch ..) => some c.evaluatesArguments
      | _ => none
    | .overlap .. | .call .. => some c.evaluatesArguments
    | _ => none

#eval InPlaceMoments.expect "capture, launch and the two calls" controls (some [false, false, true, true])

example (next : SourcePt) (plain : next.caller = none) :
    (Control.goto next).evaluatesArguments = true := by
  simp [Control.evaluatesArguments, plain]

example (entry next : SourcePt) (args : List (String × Held)) (dest : Option Place) :
    (Control.start entry args dest next none).evaluatesArguments = true := rfl

end LaunchArguments
