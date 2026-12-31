module

public import Whitefoot.DescribeProof.Headers.Increment
public import Whitefoot.DescribeProof.Headers.Unwritten

/-!
# A loop goes on (part L8, #2265)

The comparison uses the first entry for the store and the most recent visit
for the counter. Both are linked to the valuation of the same back edge.
-/

@[expose] public section


namespace Kernel

open DescribeProof DescribeProof.Headers StateProof StateProof.Iterations FormsProof

/-- Every further iteration preserves the locations, the presence of the
observed contents, the binder step and the valuations of the entering state. -/
theorem loopsGoOn : LoopsGoOn := by
  intro covered _ _ _ _ _ R w permits src env start received h free m prior so
  intro s f ready arrives q p e acts eacts i st est a b inputs out into next stateE state taken way
  have H := h.static
  have land := (h.runsAt free (newest_reached so.execution)).toLandsAt
  refine ⟨since_exists H.reads into way.1 (next_edge H.reads into next), ?_⟩
  intro visited previous earlier since
  obtain ⟨took, entry, constants, v, hv, cov⟩ := next_keeps covered H into stateE next state taken since
  obtain ⟨u, hu, _, keeps, _⟩ := next_back covered H into next stateE state taken since hv cov
  obtain ⟨nexts, listed, wf, formed, _, _, kept⟩ := RootsLive.header_formed H into stateE
  have mem := listed p acts st next state
  have parts := headerParts_of H.laws formed
  obtain ⟨a0, v0, F, _⟩ := run_from_first covered H into stateE wf formed (traced_run (since_visit since)) hu
  have code := acceptedCodeFormed R src H.accepts H.reads
  obtain ⟨Q, _, atQ, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) q previous earlier
    H.laws H.sound H.accepts.headers code (traced_run (since_visit since))
  have wfI := (Grows.acts H.laws (DescribeProof.Formed.accepted_wellFormed R src H.accepts H.reads H.laws _ _ state)
    ((formed_into code atQ).1 p acts next st state)).two
  have shares : SharesRoots (est.applyAll eacts) (st.applyAll acts) :=
    ⟨wfI, parts.known _ mem, parts.roots _ mem, fun x hx y hy => (parts.params x hx y hy).2.2 _ mem⟩
  have unwritten : UnwrittenKept (R.setting src) (est.applyAll eacts) i previous b := by
    refine unwritten_of_versions H.laws wf parts shares F cov ?_ entry constants ?_
    · intro r root
      obtain ⟨_, first, last⟩ := next_places covered H into stateE next state taken since root
      exact last.trans first.symm
    · intro r old now spared root last plain visible
      exact stretch_stay covered H into stateE next state taken since kept mem wfI hv cov
        (Identities.keeps_trans F.inputs keeps) spared root last visible
  refine ⟨unwritten, next_binder covered H into stateE next state taken since,
    next_counter covered land so ready arrives into stateE next state taken way since unwritten, took, ?_⟩
  intro z hz covers
  obtain ⟨x, admits, holds, link, _⟩ := next_back covered H into next stateE state taken since hz covers
  exact ⟨x, admits, holds, link⟩

end Kernel
