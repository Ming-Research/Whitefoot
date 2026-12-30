import Whitefoot.DescribeProof.Expressions.InstanceGiven
import Whitefoot.SafetyProof.HostRelocation
import Whitefoot.SafetyProof.HostDestinations

namespace Kernel.MemberEntry
open CallProof

/-- The nonwaiting case of the member control after inversion of enterTarget.
The storage obligations concern the captured operands at the cut. They
do not depend on equality of any consumed value with a later reading. -/
theorem Edge.hostFromInstance
    {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    {child : Strand SourcePt} {f : Frame SourcePt}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    {caller e target ts fn writes hs xs}
    (inst : instanceOf? (R.params src) (R.source src) caller none e = some (target, ts))
    (kind : target.kind = .host fn writes false)
    (pass : passArgs target.params hs = .ok xs)
    (w : MemberAt) {dest : Place} {q : SourcePt} {args ps t events}
    (values : (hs.filterMap fun | .owned v => some v | _ => none) = args)
    (mapped : (writes.flatMap fun x =>
      (((boundArgs (referencesOf target.params) xs).lookup x).bind (·.targets)).getD []).map
        (w.place f.act) = ps)
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false (w.place f.act dest) ps q)) t events)
    (last : ∀ sig ty written, R.declaration src target.name = some (sig, ty, written) →
      ∀ v, typedHeld (R.setting src) (.owned v) ty = true →
        Writable t child.writes (child.reached (w.place f.act dest)) (.owned v))
    (initial : ∀ sig ty written d, R.declaration src target.name = some (sig, ty, written) →
      (R.stateParams src).declared target.name = some d →
      DeclarationAgrees R src target sig ty written d →
      ∀ (params : List (RootEntry (R.setting src).toRelSetting)) targets,
      params.map (·.held) = hs.map (w.held f.act) →
      HostPassed (R.setting src) sig args ps params targets →
      ∀ x ∈ targets, ∀ v, typedHeld (R.setting src) (.owned v) x.2 = true →
        Writable t child.writes (child.reached x.1) (.owned v))
    (keep : ∀ p ∈ ps, p.covers (w.place f.act dest) = true → p = w.place f.act dest)
    (order : ps.Pairwise fun p r => p.covers r = true → p = r) :
    CutOperands R src child f t (.finish (.host fn args false (w.place f.act dest) ps q)) := by
  obtain ⟨offset, found⟩ := DescribeProof.CallTaken.instance_target inst
  apply edge.hostOperands lookup frames path decls agree found kind
  intro sig ty written d declared state ag
  obtain ⟨params, targets, passed, actual⟩ := hostPassedOfBindings ag kind f.act pass
  obtain ⟨moved, held⟩ := HostRelocation.passed w f.act passed actual
  rw [values, mapped] at moved
  exact ⟨_, _, moved, edge.hostSlots names lookup path moved.2.2.2.2
    (last sig ty written declared) (initial sig ty written d declared state ag _ _ held moved)
    keep order⟩

#print axioms Edge.hostFromInstance

end Kernel.MemberEntry
