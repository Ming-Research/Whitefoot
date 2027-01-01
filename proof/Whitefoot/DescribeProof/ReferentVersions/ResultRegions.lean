module

public import Whitefoot.DescribeProof.ReferentVersions.ResultStorage
public import Whitefoot.DescribeProof.CalleeEnds.ExitSources
public import Whitefoot.StateProof.EntryApart

/-! # Regions of a result destination at the caller's original arguments -/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof StateProof.WholeTyped RegionReads DescribeProof DescribeProof.RootsMade

variable {σ : StateSetting}

/-- Only direct positions in clauses need to be present. A row has its own
selection proof, including for the suffix of an unoccupied slot. -/
structure EntryOffsets (σ : StateSetting) (d : FormalReads) (eval : Term → Option Int) : Prop where
  counted : ∀ row ∈ d.rows, ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int)
  known : ∀ region ∈ (clausesOf d).regions σ eval true, ObservationStep.missing ∉ region

theorem EntryOffsets.selecting {d : FormalReads} {eval : Term → Option Int} {ty : σ.Ty}
    (offsets : EntryOffsets σ d eval) (rows : ∀ row ∈ d.rows, row.Selects σ ty) :
    ∀ o ∈ d.regions σ eval false, Selecting σ (fun x => eval (.name x)) o ty := by
  intro o mem
  have clause : o ∈ (clausesOf d).regions σ eval true → Selecting σ (fun x => eval (.name x)) o ty :=
    fun ho => plain_selecting _ _ (EntryApart.clause_plain o ho) (offsets.known o ho)
  unfold FormalReads.regions at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.1 mem
      exact row_selecting row (rows row hr) (offsets.counted row hr)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 mem
      exact clause (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨(List.mem_filter.1 hu).1, rfl⟩, rfl⟩)))
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 mem
    exact clause (List.mem_append_right _ (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨(List.mem_filter.1 hu).1, rfl⟩, rfl⟩))

/-- Read the entry versions at their original bindings, even when the
current version of a parameter holds a different value. -/
theorem frozen_at_start (laws : StateLaws σ) {sig : EntrySig σ} {a b : ArrivalAt σ} {T : State σ}
    (arrival : EntryArrival σ sig b) (entry : a.entry = b.entry)
    (places : ∀ p ∈ sig.params, a.place p.1 = b.place p.1)
    (wf : T.WellFormed = true) (nodes : ∀ n ∈ (entryRoots σ sig).nodes, n ∈ T.nodes) (x : String) :
    let d := formalReads σ sig x
    frozenIndex T a.entry (a.inputs d) d = entryIndex σ sig b.entry (entryFrame σ sig b).roots d := by
  intro d
  unfold entryIndex
  rw [← entry_frozenIndex laws arrival x, entry]
  apply frozenIndex_eq
  intro y hy
  obtain ⟨⟨z, t, ref⟩, hp, eq⟩ := List.mem_map.1 (show y ∈ sig.params.map (·.1) from hy)
  change z = y at eq
  subst y
  obtain ⟨p, h, at_, held, _⟩ := arrival.2.2.2.1 z t ref hp
  have read := (entry_param_content laws arrival hp at_ held).1
  refine ⟨(JoinCovered.within_tyOf wf nodes (Iterations.has_of_content read)).symm, ?_⟩
  have same : a.place z = b.place z := places _ hp
  rw [Iterations.inputs_content a d hy, same, at_, Option.bind_some, entry, arrival.2.1, held, read]

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {q : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 a2 : ArrivalAt (R.setting src)}

/-- At a nested activation the entry comparison provides the positions.
The program's first activation has no calling row. -/
theorem result_regions (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (at_ : ArgumentsAt R src m prior s f q before info after st inputs a1 args)
    (entry : a2.entry = a1.entry) (place : a2.place = a1.place)
    (initial : ∀ first g, Execution (R.started src start received) env [first] → Ready first s g →
      ∀ fn ∈ (R.source src).fns, g.point = entryOf fn → ∀ sig, (R.stateParams src).entry fn = some sig →
        let b := R.reading src first [] s g
        EntryArrival (R.setting src) sig b → ∀ r d, (r, d) ∈ (entryRoots (R.setting src) sig).known →
          EntryOffsets (R.setting src) d (entryIndex (R.setting src) sig first.store
            (entryFrame (R.setting src) sig b).roots d)) (r : String) :
    TargetRegions (callContinuation (R.setting src) (st.applyAll before) info) a2 r := by
  letI := R.bodyTypes src
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨⟨first, prev, g, e, began⟩, _⟩ := traced_places know h.accepts so.execution at_.traced (List.suffix_refl _)
  obtain ⟨sig, into⟩ := began.into
  obtain ⟨_, _, _, way⟩ := began.way
  obtain ⟨fn, hg, ename, sigEntry⟩ :
      ∃ fn ∈ (R.source src).fns, e.fn = fn.name ∧ (R.stateParams src).entry fn = some sig := by
    rcases HeaderCounters.symbolic_own_named h.reads (HeaderCounters.into_mem into (by intro h; cases h)) with
      bad | ⟨fn, hg, name, _, found, eq⟩ | ⟨_, _, _, bad, _⟩
    · exact bad.elim
    · cases eq
      exact ⟨_, hg, name, found⟩
    · cases bad
  have name := began.fn.trans ((way_fn h.reads way).symm.trans ename)
  obtain ⟨point, _, _, i, j, body, decl, view, n, o, K, _⟩ := began_row h covered free so began hg name
  have node : w.nodeOf.node (entryOf fn) = some (i, j) := by rw [← point]; exact K.node
  have arrival := began.arrival sig into
  have earlier : DescribedSoFar (R := R) src env start received first prev := by
    rcases List.suffix_cons_iff.1 began.sub with eq | sub
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact so
    · exact soFar_before so sub
  have record := CalleeEnds.exit_record h.accepts h.reads h.laws hg sigEntry arrival.1 at_.state name
  obtain ⟨_, good, call⟩ := call_transfer h.accepts h.reads at_.into at_.state
  obtain ⟨adds, wf⟩ := Identities.acts_ok h.laws before st record.wf good
  obtain ⟨_, _, _, _, calls, _⟩ := transfersExtend _ (R.derives src) h.laws
  have grows := calls _ _ wf call
  have once := (call_from h.laws wf call).once (acts_once h.laws (Extend.wellFormed_iff.1 record.wf) good
    (states_once h.accepts h.reads h.laws _ _ at_.state))
  intro old mem d formal ty typed
  have posted := post_listed at_.into at_.state
  obtain ⟨_, _, listed⟩ := listed_at_entry (pre := []) (post := after) h.static hg posted name node K.code K.view
    formal (once.listed_ver mem) typed
  have known : (r, d) ∈ (entryRoots (R.setting src) sig).known := by
    rw [← (KnownReferents.source_entry h.reads hg sigEntry).known]
    change (r, d) ∈ knownOf R src fn
    rw [← (known_along (pre := []) (post := after) h hg posted name).2]
    exact Growing.known_of_formal formal
  have offsets : EntryOffsets (R.setting src) d (entryIndex (R.setting src) sig first.store
      (entryFrame (R.setting src) sig (R.reading src first prev s g)).roots d) := by
    by_cases empty : prev = []
    · subst prev
      exact initial first g earlier.execution began.ready fn hg point sig sigEntry arrival r d known
    · have pos := (h.entered free first prev earlier.execution earlier.inOrder empty s g began.ready began.arrives
        began.first fn hg point sig sigEntry i j body decl view n o K.node K.code K.view).1
      exact ⟨pos.counted r d known, pos.known r d known⟩
  obtain ⟨x, _, _, _, rfl⟩ := HeldReferences.entry_observed_of_mem arrival.1 known
  have same := entry.trans (at_.entry.trans (began.entry.trans began.read.symm))
  have places : ∀ p ∈ sig.params, a2.place p.1 = (R.reading src first prev s g).place p.1 := by
    obtain ⟨_, found, _, names, _⟩ := h.reads.entry fn hg
    cases sigEntry.symm.trans found
    intro p hp
    have own := (FormsProof.params_own h.reads hg p.1 (by rw [← names]; exact List.mem_map_of_mem hp)).1
    rw [place, at_.place, FormsProof.reading_place own, FormsProof.reading_place own, began.act_]
  have index := frozen_at_start h.laws arrival same places grows.2
    (fun k hk => grows.1.1.1 k (adds k (record.nodes k hk))) x
  rw [began.read] at index
  rw [index]
  exact offsets.selecting listed.selects

end Kernel.ReferentVersions
