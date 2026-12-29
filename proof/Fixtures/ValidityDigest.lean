import Whitefoot.FirstCaseProof.FactsParts
import Whitefoot.WholeCaseSettings

/-!
# The validity digest along the first concurrent case

`ValidityDigestProof.lean` proves that a digest answers as its trace does.
These checks run it: along one execution with its whole trace the digest gives
the answers of the trace, and binds and ends references in it. The keys the
facts closure gathers (`FactsClosure.lean`) carry a digest each, and they are
as many as the keys without it, so carrying it splits none.
-/

namespace ValidityDigestCheck

open Kernel

/-! ## Along an execution with its whole trace -/

def env : Env := ({} : Env).unordered

def runFrom : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m =>
    match strandSteps firstCaseCode env m with
    | [] => [m]
    | x :: _ => m :: runFrom n x.2

def run : List (Machine SourcePt) := runFrom 200 (Machine.start firstCaseCode)

def boundRoots (t : Array Event) : List Root :=
  t.toList.filterMap fun e => match e.kind with
    | .refBind r _ _ => some r
    | _ => none

def answersAlike (t : Array Event) : Bool :=
  (boundRoots t).all fun r =>
    (ValidityDigest.ofTrace t).valid r == refValid t r &&
      decide ((ValidityDigest.ofTrace t).range r = firstCaseStateSetting.withOwnership.rangeBinding t r)

#guard run.all fun m => answersAlike m.trace
-- The run binds references, and some of them end.
#guard run.any fun m => !(boundRoots m.trace).isEmpty
#guard run.any fun m => (boundRoots m.trace).any fun r => !refValid m.trace r

/-! ## Where an atomic statement completes [SHARE-2] -/

def object : ObjId := ([], 0)
def inState (path : Path) : Place := { root := .state object, path }
def holder (s : StrandId) : Root := .binding (s, 0) "p"
def event (s : StrandId) (kind : EvKind) : Event := ⟨s, kind, s, false⟩

/-- A reference into an object's state, a range over it, and one that a key set
in it selects. -/
def intoState : List Held :=
  [.ref (inState []), .range (inState []).run [inState [2]], .ref (.binding ([], 0) "k") [inState [1]]]

/-- The root strand binds a reference, and the strand `s` completes a statement
on the object `o`. -/
def completed (s : StrandId) (o : ObjId) (h : Held) : Array Event :=
  #[event [] (.refBind (holder []) (h.targets.getD []) h.support), event s (.atomicEnd o)]

-- The completion ends its own strand's references into the state, and those alone.
#guard intoState.all fun h => !(ValidityDigest.ofTrace (completed [] object h)).valid (holder [])
#guard intoState.all fun h => (ValidityDigest.ofTrace (completed [0] object h)).valid (holder [])
#guard intoState.all fun h => (ValidityDigest.ofTrace (completed [] ([], 1) h)).valid (holder [])
#guard intoState.all fun h => answersAlike (completed [] object h) && answersAlike (completed [0] object h)
-- A range that ended there keeps its capture.
#guard ((ValidityDigest.ofTrace (completed [] object (.range (inState []).run [inState [2]]))).range (holder [])).isSome

/-! ## The keys with and without their digests -/

/-- The keys that differ in something other than their digest. -/
def withoutDigest : List (FactsKey firstCaseStateSetting) :=
  firstCaseKeys.foldl (fun S k =>
    let k := { k with past := ([] : ValidityDigest) }
    if FactsKey.memIn Machine.sameKeyB S k then S else S ++ [k]) []

#guard firstCaseKeys.length == 153 && withoutDigest.length == 153
#guard firstCaseKeys.any fun k => (k.past : ValidityDigest).any (·.valid)

end ValidityDigestCheck
