import Fixtures.ProgramCorrespondence
namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

def timeCall (face : String) := inputOf (.bundle [mainFile])
    [[],Modules.Reader.stdDir,Modules.Reader.stdDir ++ ["time"]]
    [(mainFile,"fn main(clock: &std::time::Clock) -> result: std::time::Instant writes(clock) {
  let x = std::time::now(clock: clock);
  return x;
}
"),((Modules.Reader.stdDir,"modules.wfg"),"pkg::time: [];\n"),
      (libFile "time" "module.wfm",face)]

def clockFace := include_str "../../lib/std/time/module.wfm"
def clockCases := [timeCall clockFace, timeCall (clockFace.replace "current reading" "future reading")]

#guard clockCases.map hostRecords == [true,false]
#guard clockCases.map sample == [(true,[]),(false,[])]
#guard ((R (timeCall clockFace)).functions (timeCall clockFace)).any fun f =>
  f.host && ((R (timeCall clockFace)).declaration (timeCall clockFace) f.name).any fun (sig,_,types) =>
    sig.formed && sig.params.map (·.2.2) == [true] && types.length == 1

/-! ## Two calls of a host function -/

/-- A first reading of `clock`, and a second one of `other` or of the same
clock. -/
def twoReadings (second : String) := inputOf (.bundle [mainFile])
    [[],Modules.Reader.stdDir,Modules.Reader.stdDir ++ ["time"]]
    [(mainFile,"fn main(clock: &std::time::Clock, other: &std::time::Clock) -> result: std::time::Instant writes(clock)" ++
      (if second == "other" then ", writes(other)" else "") ++ " {
  let x = std::time::now(clock: clock);
  let y = std::time::now(clock: " ++ second ++ ");
  return x;
}
"),((Modules.Reader.stdDir,"modules.wfg"),"pkg::time: [];\n"),
      (libFile "time" "module.wfm",clockFace)]

/-- The number of linked declarations, what is unread, the sites, and for each
of the two calls whether its member is barred and how many of its accesses have
no place. -/
def callMembers (r : Parallel) :=
  let c := r.code.base
  (c.source.linked.length, r.unread.map (fun u => reprStr u.form), r.code.sites.map fun s => (s.first,s.count),
    (c.source.fn? "main").toList.flatMap fun f => [0,1].map fun n =>
      let v := (MemberCtx.of c.params c.source f [] (.statement [0] [n])).view
      (v.barred r.judges, (v.accesses.filter (·.place.isNone)).length))

def readingOf (p : SourceProgram) := readParallel (inputs p none 64) p

/-- Readings of two clocks may overlap; two of one clock may not. In both,
each call's accesses are those of the interface's row. -/
#guard ["other","clock"].map (fun s => (readingOf (twoReadings s)).toOption.map callMembers) ==
  [some (1,[],[([0],2)],[(false,0),(false,0)]), some (1,[],[],[(false,0),(false,0)])]
#guard ["other","clock"].all fun s => checksPass (R (twoReadings s)) (twoReadings s)

/-- A source that loses the declaration has an unread call, no call without
accesses. -/
#guard
  let p := twoReadings "other"
  let b := builtOf (inputs p none 64) p
  let bare : Built := { b with source := { b.source with linked := [] } }
  (b.unlinked (outerOf b)).isEmpty && (bare.unlinked (outerOf b)).length == 2

/-- Both identities of the clock's type: the interface's, and the one the
source declares it under. -/
#guard
  let p := twoReadings "other"
  (readingOf p).toOption.any fun r =>
    r.code.base.source.linked.all fun (n,d) =>
      (r.built.callable? n).any fun c =>
        d.params.map (·.2.2) != c.params.filterMap (referentOf ·.2) &&
        d.params.map (·.2.2) == (c.params.filterMap (referentOf ·.2)).map encodedTy
end ProgramReader
