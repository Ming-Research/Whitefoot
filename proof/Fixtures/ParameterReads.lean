import Whitefoot.DescribeProof.ReferentVersions.Entry
import Fixtures.InPlaceMoments
import Fixtures.ReferentVersions

/-!
# Parameter reads while waiting and after a call (#2199)

The same formation is needed before the holder read and after the place
evaluation. It can borrow the whole root. A waiting handle has no premise
about other strands holding the object. A guard emits no row events.
-/

namespace ParameterReads

open Kernel

section Waiting

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {header : Atomic}
  {seen : List (Held × Nat)} {next : SourcePt}
  (all : EvaluatingParametersValid R src env start m prior)
  (live : m.ended = none) (found : m.strand? s = some strand) (idle : strand.pending = [])
  (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers)

include all live found idle mode frames

example {acc st a held v} {name r : String} {path : SPath} {later : List (Act (R.setting src))}
    (row : InRow R src m prior s f acc (.read name r path :: later) st a held)
    (given : held v) (covers : CoversUnder (R.setting src) st a v) :
    formalValid st a r = true :=
  ((all.waiting live found idle mode frames).atCut row given covers).read List.mem_cons_self

example {rd : ActReads (R.setting src)} {name p fuel steps q r ty extent later st a held b out v}
    (place : placeActs rd name fuel p = some (steps, q))
    (row : InRow R src m prior s f [] (steps ++ .form name r [] ty extent :: later) st a held)
    (taken : ActsTaken (R.setting src) st steps a b held out)
    (valid : ValidWith m s f.readAct [] (st.applyAll steps) b)
    (given : out v) (covers : CoversUnder (R.setting src) (st.applyAll steps) b v) :
    formalValid st a r = true ∧ formalValid (st.applyAll steps) b r = true :=
  (all.waiting live found idle mode frames).formBoth place row taken valid given covers

end Waiting

end ParameterReads
