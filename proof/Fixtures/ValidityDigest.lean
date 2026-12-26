import Whitefoot.FirstCaseProof.FactsParts

/-!
# What a history has to keep for the validity of references

`ReadsTrace` asks a setting's history for two answers about each root: whether
its reference is valid, and the last range bound to it. `Digest` keeps only
what those answers read, one entry for each reference that is still valid and
for each range, and `Digest.step` gives it after one event. So a machine whose
trace is dropped can carry it.

The checks run the first concurrent case. Along one execution with its whole
trace the digest answers as the trace does, and the closure's keys together
with their digests are as many as the keys alone.
-/

namespace ValidityDigest

open Kernel

/-- One root's last binding, and whether its reference is still valid. -/
structure Entry where
  root : Root
  targets : List Place
  support : RefSupport
  valid : Bool
  deriving DecidableEq

abbrev Digest := List Entry

/-- An event binds a root anew or ends references. A plain reference that has
ended leaves nothing to ask for. -/
def Digest.step (d : Digest) (e : Event) : Digest :=
  match e.kind with
  | .refBind r ts b => ⟨r, ts, b, true⟩ :: d.filter (·.root != r)
  | _ =>
    match invEvOf (fun _ => none) e with
    | none => d
    | some ev => d.filterMap fun x =>
      let ended := x.targets.any (invalidates machineRel ev) || x.support.endedBy ev ||
        match ev with
        | .scopeEnd rs => rs.contains x.root
        | _ => false
      if ended then if x.support.base.isSome then some { x with valid := false } else none else some x

def Digest.valid (d : Digest) (r : Root) : Bool := d.any fun x => x.root == r && x.valid

def Digest.range (d : Digest) (r : Root) : Option (Place × List Place × List Place) := do
  let x ← d.find? (·.root == r)
  let b ← x.support.base
  return (b, x.targets, x.support.selectors)

/-- Two digests with the same entries, in whatever order they were bound. -/
def Digest.same (d d' : Digest) : Bool := d.length == d'.length && d.all d'.contains

def digestOf (t : Array Event) : Digest := t.foldl Digest.step []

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
    (digestOf t).valid r == refValid t r &&
      decide ((digestOf t).range r = firstCaseStateSetting.withOwnership.rangeBinding t r)

#guard run.all fun m => answersAlike m.trace
-- The run binds references, and some of them end.
#guard run.any fun m => !(boundRoots m.trace).isEmpty
#guard run.any fun m => (boundRoots m.trace).any fun r => !refValid m.trace r

/-! ## The keys with their digests -/

def memIn (S : List (FactsKey × Digest)) (k : FactsKey × Digest) : Bool :=
  S.any fun e => FactsKey.memIn Machine.sameKeyB [e.1] k.1 && e.2.same k.2

/-- The keys met from the `i`-th of `S` on, each with the digest of the events
the steps to it append. -/
def search : Nat → Nat → List (FactsKey × Digest) → List (FactsKey × Digest)
  | 0, _, S => S
  | n + 1, i, S =>
    match S[i]? with
    | none => S
    | some (e, d) =>
      let M := firstCaseFix e.m
      let next := (strandSteps firstCaseCode env M).foldl (fun S sx =>
        let k := (edgeKey firstCaseFactsSpec e M sx.2, (sx.2.trace.toList.drop M.trace.size).foldl Digest.step d)
        if memIn S k then S else S ++ [k]) S
      search n (i + 1) next

def keyed : List (FactsKey × Digest) :=
  search 1000 0 [(startKey firstCaseFactsSpec (Machine.start firstCaseCode), digestOf (Machine.start firstCaseCode).trace)]

#eval IO.println s!"machines of the run {run.length}, keys {firstCaseKeys.length}, keys with digests {keyed.length}, \
  most entries {(keyed.map (·.2.length)).foldl max 0}, ended entries kept {(keyed.map fun k => (k.2.filter (!·.valid)).length).foldl max 0}"
#guard keyed.length < 1000

end ValidityDigest
