module

public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.DescribeProof.ClauseReads.Declared
public import Whitefoot.DescribeProof.EntryRows

/-!
# The reads of a host call's return

The executed row identifies the host instance. Its declaration supplies
only written postconditions, and none of their reads selects a referent.
-/

@[expose] public section


namespace Kernel.ClauseReads

open DescribeProof

theorem hostReadsValues {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (of : String → Prop) :
    HostReadsValues R src of prior := by
  intro s act made earlier g strand store events fn args waits dest writes next row q before after info st into state
    _ name _ c tag hc u hu
  have reached := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have plain := Others.ready_plain (h.runsAt free reached) row.ready
  obtain ⟨f, _, _, _, _, fired⟩ := EntryCalls.row_fired h.accepts h.reads plain state
    (EntryRows.source_begins (ph := 0) plain (by exact fun no => no) row.row)
  obtain ⟨_, ⟨_, _, t, ws, ends, _, _, _, found, kind⟩, _⟩ := fired
  unfold instanceAt at found
  obtain ⟨tok, _, target⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨sig, ty, written, d, _, declared, agrees⟩ := h.declarations _ _ _ target
  obtain ⟨same, close, _, _, none_⟩ := agrees.host fn ws ends kind
  obtain ⟨_, decl, contract, ctx, -⟩ := continuation_declared h.reads into
  rw [← same, name] at declared
  cases decl.symm.trans declared
  have eq : info.contract = sig.contract := by
    rw [contract, agrees.contract, close]
    simp [Contract.promising]
  have empty : info.carriedPosts = [] := by
    unfold CallInfo.carriedPosts
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro p hp
    rw [ctx] at hp
    simp only [invariantPositions, agrees.supplied, ite_true, List.append_nil] at hp
    split at hp
    · cases hp
    · obtain ⟨⟨_, _⟩, _, mem⟩ := List.mem_flatMap.1 hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      intro bad
      cases bad
  rw [CallInfo.returnClauses, empty, eq, List.map_nil, List.append_nil] at hc
  obtain ⟨e, he, same⟩ := List.mem_map.1 hc
  apply none_ e he
  rw [same]
  exact hu

end Kernel.ClauseReads
