import Whitefoot.DescribeStatements.Headers

/-!
The site step begins the members from the activation that
reached the site and carries the member return to its next point.
`DescribeProof/SiteReturns.lean` uses `HeaderPartsFollow` where a site
precedes a loop header. `DescribeProof/HeaderParts.lean` proves that a
partially written referent's version follows the store at the header.
-/

namespace Kernel

variable {R : Reader}

/-! ## Piece 6: the steps of an overlap site (#2024) -/

/-- The last step of an execution, to `m` from the machine before it, left the
activation of strand `s`, now in frame `f`, at the statement it was at: what the
state there reads, the edges the joins took and what the hidden slots hold are as
they were, no reference of the state's roots becomes valid (`ValidFrom`), and the
step starts no call, so the arguments of those started before are kept. -/
def StepKeepsArrival (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∃ m0 before f0, prior = m0 :: before ∧ Ready m0 s f0 ∧ f0.readAct = f.readAct ∧
    SPt.of f0.point = SPt.of f.point ∧
    ∀ inputs, R.Traced src s f0.readAct (m0 :: before) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
      Settles (R.symbolic src) (R.derives src) (SPt.of f0.point) inputs (R.reading src m0 before s f0)
          (R.reading src m prior s f) ∧
        R.ValidFrom src f0.readAct (SPt.of f0.point) (R.reading src m0 before s f0) (R.reading src m prior s f) ∧
        (R.reading src m prior s f).took = (R.reading src m0 before s f0).took ∧
        (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m prior s f) inputs) ∧
        (R.SlotsHold src f0 (R.reading src m0 before s f0) inputs →
          R.SlotsHold src f (R.reading src m prior s f) inputs) ∧
        (R.StartedHold src (m0 :: before) s f0 inputs → R.StartedHold src (m :: prior) s f inputs)

/-- What the steps that begin and end an overlap site's members are of the
activation that reached it, where its members run in order.

- `launches`: the step that begins the members leaves that activation at the
  statement it was at, now its first member's.
- `returns`: a member's return leads from the point after its statement's call
  to the next member's statement, or, after the last, to the one the site goes
  on at, by what the statement's edge passes: the invariants, a loop's header
  and a join. -/
structure SiteMembersTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  launches : ∀ s f, Ready m s f → Reader.Launches (m :: prior) s f → StepKeepsArrival R src m prior s f
  returns : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    p.returnsMember = true → R.ReachedFrom src m prior s f (SPt.of p)

/-- `SiteMembersTake`, and of the step that reads the values the members are
given (`prepares`) that it leaves the activation at the statement it was at too. -/
structure SiteStepsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop extends SiteMembersTake R src env start m prior where
  prepares : ∀ s f, Ready m s f → Reader.Prepares (m :: prior) s f → StepKeepsArrival R src m prior s f

/-- An overlap site's own steps, where the code is formed. A loop's back edge
can leave the return of a site's last member, so the versions over it take
`HeaderPartsFollow`. The step that reads outer reference variables before a
launch is not asked here: `prepares` is proved of executions that launch no
site, and #2253 owes it of the others, with the members given such variables. -/
def SiteStepsTaken : Prop :=
  AcceptedCodeFormed → HeaderPartsFollow → EverySited SiteMembersTake

end Kernel
