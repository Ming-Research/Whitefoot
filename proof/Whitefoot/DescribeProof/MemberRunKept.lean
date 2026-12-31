module

public import Whitefoot.DescribeProof.MemberRunTurn
public import Whitefoot.DescribeStatements.Sites

/-!
# The roots and activations at a run under the described premises

`EveryViewed` takes `DescribePremises`, whose `unlaunched` excludes every
row that installs members. The step at a run is then the one that reads the
references, and it keeps the whole store. #2253 removes `unlaunched`; from
then on the installation needs `runReadingAt`, whose condition on the scope
of the selected bindings this file does not discharge.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open ViewedArrivals ReadyArrivalsProof

/-- No strand of an execution that launches no group installs members. -/
theorem RunTurn.excluded {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId}
    {f g : Frame SourcePt} {x : Strand SourcePt} {fs : List (Frame SourcePt)} {site : SourceSite}
    {fn : SourceFn} {es : Launch.Entries SourcePt} {next : SourcePt}
    (never : LaunchesNone b env) (reach : Reaches b env (Machine.start b) m)
    (turn : RunTurn b env m u s f g x fs site fn es next) : False := by
  have r := turn.running
  exact never m x.id x g ⟨reach, r.live, r.lookup, r.empty, r.mode, fs, r.frames⟩ _ _ _ _ _ r.row

/-- `NamesKept.roots` and `NamesKept.acts` for every step `LaunchNamesKept`
speaks of. The execution is the only evidence used; in particular the
description of earlier machines and the absence of races are not. -/
theorem runKept : AcceptedCodeFormed → EveryViewed fun R src _ _ m prior => ∀ m0 before s f, prior = m0 :: before →
    Ready (m0.asStatements (R.code src)) s f → (R.code src).launchesRun f.point = true →
    m.strand? s ≠ m0.strand? s →
      (∀ r, R.ReadsRoot src (m0.asStatements (R.code src)) (before.map (Machine.asStatements (R.code src))) s f r →
        (m.asStatements (R.code src)).store.root? r = (m0.asStatements (R.code src)).store.root? r) ∧
      (∀ a n, R.ReadsRoot src (m0.asStatements (R.code src)) (before.map (Machine.asStatements (R.code src))) s f
          (.binding a n) →
        (a ∈ (m.asStatements (R.code src)).store.acts ↔ a ∈ (m0.asStatements (R.code src)).store.acts)) := by
  intro _ R w permits src env start received h _ m prior so m0 before s f eq ready run changed
  subst eq
  obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail so.execution
  have reach := newest_reached earlier
  have ordered := so.inOrder.before reach (.step _ _ _ from_ step (.refl _))
  have here := located (b := R.started src start received) h.accepts h.contexts.sites h.rows.texts h.rows.once
    reach ordered
  rcases runTurn (b := R.started src start received) here h.contexts.sites reach step so.inOrder ready run changed with
    same | ⟨_, _, _, _, _, _, _, turn⟩
  · have same : (m.asStatements (R.code src)).store = (m0.asStatements (R.code src)).store := same
    rw [same]
    exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  · exact (turn.excluded h.unlaunched reach).elim

#print axioms RunTurn.excluded
#print axioms runKept

end Kernel.DescribeProof.MemberStacks
