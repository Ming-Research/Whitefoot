import Whitefoot.DescribeProof.SavedPlaces.Slots
import Whitefoot.DescribeProof.HeldReferences.HeaderPaths
import Whitefoot.StateProof.Header.SummaryPlaces

/-!
# A header passed earlier in the run [STATE-5]

At an earlier visit the full header covers the arrival. This determines
an ordinary root even when the binder has changed its version. A formal
cannot be the binder, so its version still comes from the overlay.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderArrived
open StateProof.HeaderPlaces StateProof.Iterations StateProof.SavedInput

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w : SValuation}

theorem covered_reference (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true)
    (cover : CoversUnder σ I a v) (inputs : HeaderInputs σ E h a v w)
    (visit : I = E ∨ (h.keptByNexts E nexts = true ∧ I ∈ nexts ∧ GrowthAt E I h a v))
    (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    {root x y ev : String} {g : Held} {locs : List HeaderLoc}
    (first : E.rootVer root = some ev) (subset : locs ⊆ I.allLocations x)
    (type : (header σ derives E h).readMeasures.tyOf y = I.tyOf x)
    (ref : NamedReference I v a x root g locs) :
    NamedReference (header σ derives E h).readMeasures w a y root g locs := by
  let T := (header σ derives E h).readMeasures
  have made := FormsProof.header_made laws derives wf formed
  have reads := ClauseReads.headerReads laws derives wf formed
  have known : I.known = E.known ∧ ∀ k ∈ E.nodes, k ∈ I.nodes := by
    rcases visit with rfl | ⟨kept, next, _⟩
    · exact ⟨rfl, fun _ h => h⟩
    exact ⟨(headerParts_of laws formed).known I next, backedge_nodes laws kept next⟩
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed (wellFormed_iff.1 wf) first
  obtain ⟨bv, summed, bt⟩ := HeaderBinder.summaries_typed laws wf formed first typed
  obtain ⟨z, ver, zt⟩ := HeldReferences.header_target_root laws derives wf formed summed bt
  have same := formal_known wf made.wf made.known root
  have store : rootContent T a root = rootContent I a root := by
    unfold rootContent
    rw [same, formal_known wf wi known.1]
  have proj := projection_known wf made.wf made.known root
  have parent : (E.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (E.projectionOf root).bind (contentIn (evalAll σ v I)) := by
    cases hh : E.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hh
      exact ClauseReads.content_shared wf wi made.wf known.2 made.enters inputs.1
        (has_of_isVal (wf_known wf (root, d) (known_of_formal formal)).2)
  have shared_value : ∀ other, (headerSummaries E h).rootVer root = some other →
      (E.formal? root).isSome = true →
      contentValue (evalAll σ w T) z = contentValue (evalAll σ w (headerSummaries E h)) other := by
    intro other found shared
    have away : ∀ b, h.counted = some b → root ≠ b.root := by
      intro b hb eq
      rw [eq, counter_plain formed hb] at shared
      cases shared
    have quiet := FormsProof.header_quiet laws derives (wellFormed_iff.1 reads.wf)
    have more := readMeasures_more laws (header_wf laws derives (wellFormed_iff.1 reads.wf)).2
    have eq := Option.some.inj (ver.symm.trans (((quiet.trans more.quiet).rootVer root).trans
      ((reads.roots root away).trans found)))
    subst other
    rw [Writes.contentValue_eq, Writes.contentValue_eq,
      content_cases w reads.wfs made.wf made.sub (.inl (has_of_isVer
        (wf_rootVer reads.wfs (root, z) (mem_of_lookup _ found))))]
  refine ⟨z, ver, ?_⟩
  rw [type, zt, proj, parent, store, inputs.2.2.1.trans cover.2.1.symm]
  rcases visit with entry | ⟨kept, next, growth⟩
  · subst I
    obtain ⟨old, found, names⟩ := ref
    have eq := Option.some.inj (found.symm.trans first)
    subst old
    rw [typed] at names
    cases formal : E.formal? root with
    | none =>
      rw [ordinary_content after ver (same.trans formal), store]
      apply names.weaken (fun _ hm => hm)
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc
      exact List.mem_cons_of_mem _ (List.mem_cons.2 (.inl hc))
    | some d =>
      have outside : root ∉ h.summaries.map (·.1) := by
        intro mem
        obtain ⟨⟨r, ls⟩, hr, eq⟩ := List.mem_map.1 mem
        change r = root at eq
        subst r
        rw [((HeaderSummary.headerFormed_of formed).typed root ls hr).2] at formal
        cases formal
      have base := ((HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).others root outside).symm.trans summed
      have mix := entering_mix laws wf formed inputs first typed base (fun _ => summed)
      rw [shared_value bv summed (by rw [formal]; rfl)]
      have mixed := names.mixed List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) mix
      apply mixed.weaken (fun _ hm => hm)
      intro c hc
      rcases List.mem_cons.1 hc with eq | tail
      · exact List.mem_cons.2 (.inl eq)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
  · have moved := next_named laws wf wi formed kept next cover inputs growth first subset ref
      (z := contentValue (evalAll σ w T) z)
      (fun _ _ ordinary _ => (ordinary_content after ver (same.trans ordinary)).trans (congrArg ownedOf store))
      shared_value
    rw [projection_known wf wi known.1, first, Option.bind_some, typed] at moved
    exact moved

end Kernel.DescribeProof.SavedPlaces
