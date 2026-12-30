import Whitefoot.DescribeProof.HostStore
import Whitefoot.DescribeProof.EntryArguments

/-! # Type paths for host writes at the argument arrival -/

namespace Kernel.DescribeProof.HostCalls

open StateProof StateProof.CallWrites

/-- Keep the actual parameter and its selected target together. A range
uses the type path of each element of the same capture. -/
theorem target_at_host {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (led : EveryDescribed CallLed) (selects : EveryDescribed SelectsReferences)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5) (well : (st.applyAll pre).WellFormed = true)
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {sig : EntrySig (R.setting src)}
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (ret : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (captures : EntryArguments.Captures sig a1.store params)
    (live : ∀ x r held ty rty, info.refs.lookup x = some r →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ((st.applyAll pre).canon r) = some held →
      (st.applyAll pre).tyOf ((st.applyAll pre).canon r) = some ty → (R.setting src).referent ty = some rty →
      LiveReference st (R.reading src made earlier s g) inputs pre a1 out v r)
    {x : String × RowRegion} (mem : x ∈ callWrites (R.setting src) info (st.applyAll pre).canon) :
    let S := st.applyAll pre
    let memo := evalAll (R.setting src) v S
    ∃ e ∈ params, ∃ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee ∧
      ∃ t ty p, (R.setting src).referent e.ty = some ty ∧ chosenTargets S v x = [t] ∧
      targetAt (R.setting src) S v a1.store t e.held ty = true ∧
      contentIn memo (S.rangeSource t.root x.1).ref = some e.held ∧
      (S.tyOf (S.rangeSource t.root x.1).ref).bind (R.setting src).referent = some ty ∧
      captureTyped (R.setting src) ty (sig.ranges.lookup e.name) a1.store p e.held = true ∧
      ReferentThere (R.setting src) a1.store ty e.held ∧
      (∀ y ∈ e.held.typedPlaces ty, ∃ u ∈ rootPlaces S a1 t.root, ∃ path, y.1 = u.1.below path ∧
        TypeLeads (R.setting src) (tagsAt a1.store u.1) u.2 path y.2) ∧
      ∀ d c τ, S.formal? t.root = some d → a1.capture d = some c →
        (S.rootVer t.root).bind S.tyOf = some τ → ReferentThere (R.setting src) a1.store τ c := by
  intro S memo
  have before := soFar_before so row.before
  have paths := led R w permits src env start received h free made earlier before
  have selection := selects R w permits src env start received h free made earlier before
  have owed := (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).2
  have source := EntryRows.live_selection h.static selection at_.state owed at_.traced at_.taken hv cov ret live
  have formed := (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).1
  obtain ⟨⟨name, region⟩, listed, _, e, he, named, r, ref, eq, t, ty, refers, tp, held, only,
      target, content, type⟩ := Returns.write_target well formed ret mem source
  change e.name = name at named
  subst name
  rw [eq] at held tp
  have can := Growing.canon_of_has well (has_of_tyOf tp)
  have selected := only
  unfold chosenTargets at selected
  rw [eq, CallReads.targetsOf_canon can] at selected
  have here := live e.name r e.held e.ty ty ref held tp refers
  have leads := paths s g row.ready q pre info post st inputs a1 out at_ v hv cov e.name region r
    listed ref here t selected e.held ty held (by rw [tp, Option.bind_some]; exact refers)
  have mode : e.held.targets.isSome = true := by
    have good := EntryRows.owed_formed h.accepts owed at_.state
    obtain ⟨_, argument⟩ := (EntryFrame.given good ret).2 e he
    rcases argument.kind with ⟨no, _⟩ | ⟨_, _, kind⟩
    · rw [no] at refers
      cases refers
    · rcases kind with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> rw [eq] <;> rfl
  have param : (e.name, e.ty, true) ∈ sig.params := by
    rw [← passed.1]
    exact List.mem_map.mpr ⟨e, he, by simp [mode]⟩
  obtain ⟨other, _, p, found, _, cap, _⟩ := captures e.name e.ty param ty refers
  rw [FormsProof.lookup_named (List.nodup_cons.mp ret.2.1).2 he] at found
  obtain rfl := Option.some.inj found
  exact ⟨_, he, region, listed, t, ty, p, refers, only, target, content, type, cap, EntryArguments.there_of_captured cap, leads⟩

end Kernel.DescribeProof.HostCalls
