module

public import Whitefoot.DescribeProof.Expressions.ReadTypes
public import Whitefoot.DescribeProof.Expressions.RowLists
public import Whitefoot.SafetyProof.BlockResults
public import Whitefoot.SafetyProof.SiteSource

/-!
# The operations of an edge a site judges have their rows' types [OP-17, STATE-3, PAR-1]

A list of acts a site's code takes is whole (`part_lists`), so it is blocks,
each the acts of an expression the source types, or a counted binder's step.
The states along the edge have the types of the source's names, so each
operation has its row's type (`site_results`). Nothing is asked of a run.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof.Formed SiteSteps
open DescribeProof (RowFree EdgeFacts)
open DescribeProof.RootTypes (Want MovesParts leavingSlots settledFn_counts solo_entered)
open DescribeProof.RowBlocks (Whole part_lists point_typed)

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember} {D : SPt → Prop} {p : SPt}
  {st : SiteState src} {acts : List (Act (siteStateSetting src))} {bound : List (String × Owned)}

theorem whole_results
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (whole : Whole prm (siteSourceParams src prm) src f (p, acts))
    (parts : p.tag = "" → leavingSlots prm src f p.pos p.phase = true → ∀ m ∈ heldMoves prm src f p.pos p.phase,
      MovesParts (siteStateSetting src) prm src f p.pos m)
    (formed : st.actsFormed acts = true)
    (typed : ∀ pre post, acts = pre ++ post → WF (st.applyAll pre) ∧
      DescribeProof.RootTypes.Typed (Want prm (siteSourceParams src prm) src f p.pos p.phase) (st.applyAll pre)) :
    ResultsTyped st acts := by
  rcases whole.plain with free | plain
  · exact .ofRowFree free
  obtain ⟨rootTy, pageTy, map⟩ := DescribeProof.RootTypes.map_read reads hf
  refine .laid whole.laid fun pre xs post eq block => ?_
  have eq : acts = pre ++ xs ++ post := eq
  obtain ⟨wf, types⟩ := typed pre (xs ++ post) (by rw [eq, List.append_assoc])
  rw [eq] at formed
  have formed := (DescribeProof.RootTypes.formed_append (DescribeProof.RootTypes.formed_append formed).1).2
  rcases block with ⟨rd, e, fuel, name, x, read, made⟩ | counted
  · obtain ⟨q, m, B, mem, walk, rooted⟩ := point_typed reads hf map (parts plain) read
    exact SiteResults.expr_results undeclared reads laws hf map walk mem made wf.wellFormed formed
      (rooted _ wf types)
  · exact counted_results laws counted wf formed

/-- **Each operation of an edge a site judges has the type its row gives the types of its operands.** -/
theorem site_results
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)
    (h : SiteEdge prm src f ms D p st acts) : ResultsTyped st acts := by
  obtain ⟨settled, _, table, nexts, begins⟩ := settledFn_counts prm (siteSourceParams src prm) src (stepBound f) f
  obtain ⟨sameTable, sameNexts, sameStarts⟩ := siteSym_source prm src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have E := solo_entered (prm := prm) (src := src) (f := f) ms
    (sameTable.symm.trans table) (sameNexts.symm.trans nexts) (sameStarts.symm.trans begins)
  obtain ⟨inTable, inNexts, _⟩ := part_lists (prm := prm) (sp := siteSourceParams src prm) (src := src) (f := f)
    (settled := settled) entry
  have formed : st.actsFormed acts = true := (edge_differ h.steps h.batch (.refl _)).1
  have there : p.fn = f.name ∧ ∃ s, siteTable (soloCode prm src f ms) (siteJudge prm src f ms) D p = some s := by
    cases h with
    | plain q inside edge judged look _ _ =>
      exact ⟨(edge_typed reads laws hf starts F inside edge judged look formed (pre := []) (post := acts) rfl).1,
        _, siteTable_some.2 ⟨judged, look⟩⟩
    | after q inside into judged look _ _ =>
      have ends := F.each q inside judged
      rw [into] at ends
      exact ⟨(after_typed reads laws hf starts F inside into judged look (pre := []) (List.nil_append _).symm).1,
        _, siteTable_some.2 ⟨ends.1, look⟩⟩
  have whole : Whole prm (siteSourceParams src prm) src f (p, acts) := by
    cases h with
    | plain q inside edge _ _ _ _ =>
      rcases List.mem_append.1 edge with edge | edge
      · have kind := E.into (F.listed.known q inside)
        generalize SymCode.into (soloCode prm src f ms) q = i at edge kind
        cases kind with
        | same in_ =>
          refine inTable _ in_ _ ?_
          cases i with
          | entry sig => cases edge
          | join j fork inputs => exact edge
          | continuation d before info after =>
            cases List.mem_singleton.1 edge
            exact List.mem_cons_self
          | step d as => exact edge
          | header d as h => exact edge
          | invariant d as inv site => exact edge
        | header in_ _ => exact inTable _ in_ _ edge
        | redirect here first =>
          cases List.mem_singleton.1 edge
          exact .inl DescribeProof.RowBlocks.free_nil
      · have edge : (p, acts) ∈ ((soloCode prm src f ms).nexts.lookup q).getD [] := edge
        cases found : (soloCode prm src f ms).nexts.lookup q with
        | none =>
          rw [found] at edge
          cases edge
        | some xs =>
          rw [found] at edge
          exact inNexts _ (E.nexts _ (mem_of_lookup q xs _ found)) (p, acts) edge
    | after q inside into _ _ _ _ =>
      have kind := E.into (F.listed.known q inside)
      rw [into] at kind
      cases kind with
      | same in_ => exact inTable _ in_ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨fn, s, look⟩ := there
  obtain ⟨_, _, _, _, points, _⟩ := site_walked reads laws hf starts F
  exact whole_results undeclared reads laws hf whole (fun plain => (points p s look fn plain).res.parts) formed
    fun _ _ eq => h.typed reads laws hf starts F eq

/-- `site_facts` with the types of the operations read from the source. -/
theorem judged_facts {R : Reader} {parts : SiteParts R} {program : SourceProgram} {fr : Frame SourcePt}
    {fn : SourceFn} {ms : List SoloMember} {D : SPt → Prop}
    {B : SiteState (R.source program) → ArrivalAt (siteStateSetting (R.source program)) →
      (SValuation → Prop) → Prop}
    {row : List RowEvent → List (Act (siteStateSetting (R.source program))) → SiteState (R.source program) →
      ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}
    (undeclared : ∀ path row, (R.params program).callee (R.source program) path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared (R.source program) row = none)
    (reads : SiteReads (R.source program) (R.params program) (Code.consts (P := SourcePt) (R.code program)))
    (laws : StateLaws (siteStateSetting (R.source program))) (found : (R.source program).fn? fr.point.fn = some fn)
    (starts : ∀ sig, (siteStateParams (R.source program) (R.params program)).entry fn = some sig → sig.formed = true)
    (F : PointsFormed (soloCode (R.params program) (R.source program) fn ms)
      (siteJudge (R.params program) (R.source program) fn ms) D) :
    EdgeFacts (siteReader R parts) program fr fn
      (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row) :=
  site_facts reads laws found starts F
    fun edge => site_results undeclared reads laws (List.mem_of_find?_eq_some found) starts F edge

/-- `site_performs` with the types of the operations read from the source. -/
theorem judged_performs {R : Reader} {parts : SiteParts R} {program : SourceProgram} {fr : Frame SourcePt}
    {fn : SourceFn} {ms : List SoloMember} {D : SPt → Prop}
    {B : SiteState (R.source program) → ArrivalAt (siteStateSetting (R.source program)) →
      (SValuation → Prop) → Prop}
    {row : List RowEvent → List (Act (siteStateSetting (R.source program))) → SiteState (R.source program) →
      ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}
    (undeclared : ∀ path row, (R.params program).callee (R.source program) path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared (R.source program) row = none)
    (reads : SiteReads (R.source program) (R.params program) (Code.consts (P := SourcePt) (R.code program)))
    (laws : StateLaws (siteStateSetting (R.source program))) (found : (R.source program).fn? fr.point.fn = some fn)
    (starts : ∀ sig, (siteStateParams (R.source program) (R.params program)).entry fn = some sig → sig.formed = true)
    (F : PointsFormed (soloCode (R.params program) (R.source program) fn ms)
      (siteJudge (R.params program) (R.source program) fn ms) D)
    {acts : List (Act (siteStateSetting (R.source program)))} {st : SiteState (R.source program)}
    {a : ArrivalAt (siteStateSetting (R.source program))} {held : SValuation → Prop}
    (on : (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row).At acts st a held) :
    ∃ st0 a0 before after inputs out,
      SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st0 (before ++ acts ++ after) ∧
      B st0 a0 inputs ∧ st = st0.applyAll before ∧ Performs st0 before a0 a inputs out ∧
      SiteBeside held out st (siteActs st0 before) a :=
  site_performs (parts := parts) (site_typing reads laws found starts F)
    (fun edge => site_results undeclared reads laws (List.mem_of_find?_eq_some found) starts F edge) on

#print axioms judged_facts
#print axioms judged_performs
#print axioms site_results

end Kernel.SiteEdges
