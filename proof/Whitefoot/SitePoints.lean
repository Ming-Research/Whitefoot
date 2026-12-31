module

public import Whitefoot.SiteMeasures
public import Whitefoot.DescribeProof.MeasuredEdges
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.StateProof.MeasuredHeader

/-! # The evidence at a point of a member's code [STATE-2, STATE-4, STATE-5, CALL-6]

`SitePoint` is what one arrival leaves at a point: a state that covers it
under one valuation, with the types and contents the next transfer asks for.
Each transfer of `siteTransferRule` carries it on, at the valuation chosen
for the arrival before it. An operation alone adds a row fact, so the types
of row facts cross every other transfer unchanged. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Extend QuotientProof

variable {src : Source}

/-- What an arrival at a point leaves for the transfers out of it, under one
valuation. `row` and `alive` are the activation's effect row and the roots
whose versions the run follows. -/
structure SitePoint (row : List RowEntry) (alive : String → Prop) (s : SiteState src)
    (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop) (v : SValuation) : Prop where
  measured : StateProof.Measured s a prior v
  typed : RowsTyped s v
  values : ReferentVersions.AtFormals s v (ReferentVersions.ValueAt (siteStateSetting src) row alive a.store)

/-- What the setting of a member's code gives. -/
structure SiteRules (src : Source) : Prop where
  laws : StateLaws (siteStateSetting src)
  cells : SourceCells (siteStateSetting src)
  sources : MeasureSources (siteStateSetting src)

/-- The premises of the acts of one edge. -/
structure SiteEdge (row : List RowEntry) (id : ActId) (st : SiteState src)
    (acts : List (Act (siteStateSetting src))) (a b : ArrivalAt (siteStateSetting src))
    (prior out : SValuation → Prop) : Prop where
  run : Performs st acts a b prior out
  shape : ∀ act ∈ acts, EdgeShape act
  support : StepsSupport row id st acts a prior

variable {row : List RowEntry} {alive : String → Prop} {id : ActId} {s t : SiteState src}
  {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {v w : SValuation}

/-! ## Types of row facts across a transfer -/

/-- A transfer that adds no row fact keeps their types. -/
theorem RowsTyped.of_rows (typed : RowsTyped s v) (rows : RowsFrom s t) (after : t.WellFormed = true)
    (sub : ∀ n ∈ s.nodes, n ∈ t.nodes) : RowsTyped t v := by
  intro f mem holds a op ts xs source route stated known
  exact (typed f (rows f mem source) holds).step after sub a op ts xs source route stated known

/-- A row fact of a join whose condition the valuation meets is one of the
input the arrival took, up to the join's own condition. -/
theorem row_taken {σ : StateSetting} {j : String} {fork st first : State σ} {inputs : List (State σ)} {i k : Nat}
    {u : SValuation} (take : JoinCovered.Take j fork inputs i k st first (joinWhole σ j fork inputs) u) {f : Fact}
    (mem : f ∈ (join σ j fork inputs).facts) (source : f.source = .row) (holds : u.holds f.cond = true) :
    ∃ g ∈ st.facts, u.holds g.cond = true ∧ g.source = f.source ∧ g.route = f.route ∧ g.stated = f.stated := by
  have prior := RowsFrom.joined j fork inputs f mem source
  have some_ : inputs ≠ [] := List.ne_nil_of_mem take.mem
  obtain ⟨_, first', live, _, _, _, facts⟩ := JoinStages.join_grows (j := j) (fork := fork) some_
  rcases facts f prior with placed | bound
  · have base := RowsFrom.placed j fork inputs first' f placed source
    rcases List.mem_append.mp base with common | arm
    · obtain ⟨here, all⟩ := List.mem_filter.mp common
      exact ⟨f, take.formed.fact first' (List.mem_of_getElem? (JoinStages.mem_liveInputs live)) st take.mem f here
        (List.all_eq_true.mp all (i, st) take.taken), holds, rfl, rfl, rfl⟩
    · obtain ⟨⟨i', other⟩, hit, mapped⟩ := List.mem_flatMap.mp arm
      obtain ⟨g, kept, eq⟩ := List.mem_map.mp mapped
      subst eq
      obtain ⟨same, rest⟩ := take.literal hit holds
      subst same
      exact ⟨g, (List.mem_filter.mp kept).1, rest, rfl, rfl, rfl⟩
  · cases source.symm.trans bound.1

theorem RowsTyped.joined {j : String} {fork st first : SiteState src} {inputs : List (SiteState src)} {i k : Nat}
    (typed : RowsTyped st v) (fresh : st.namesJoin j = false)
    (take : JoinCovered.Take j fork inputs i k st first (joinWhole _ j fork inputs) (v.atJoin st a j i))
    (after : (join _ j fork inputs).WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ (join _ j fork inputs).nodes) :
    RowsTyped (join _ j fork inputs) (v.atJoin st a j i) := by
  intro f mem holds x op ts xs source route stated known
  obtain ⟨g, old, kept, s1, s2, s3⟩ := row_taken take mem source holds
  have before : v.holds g.cond = true := by
    rw [← holds_retook v j (some i) g.cond ((namesJoin_parts fresh).2.1 g old)]
    exact kept
  exact (typed g old before).step after sub x op ts xs (s1.trans source) (s2.trans route) (s3.trans stated) known

/-- Entering values keep the types of row facts, where each join the state
names was taken alike. -/
theorem RowsTyped.kept {prev : ArrivalAt (siteStateSetting src)} (typed : RowsTyped s v) (took : TookKept s prev a)
    (before : v.took = prev.took) (after : w.took = a.took) : RowsTyped s w := by
  intro f mem holds
  refine typed f mem ?_
  rw [← holds_of_took (v := v) (w := w) f.cond]
  · exact holds
  intro x hx
  rw [after, before]
  refine took x.join ?_
  have named : condNamesJoin f.cond x.join = true := List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true _⟩
  unfold State.namesJoin
  rw [List.any_eq_true.mpr ⟨f, mem, named⟩, Bool.or_true, Bool.true_or]

/-! ## The transfers -/

namespace SitePoint

theorem close (rules : SiteRules src) (h : SitePoint row alive s a prior v) :
    SitePoint row alive s.readMeasures a prior v := by
  have more := readMeasures_more rules.laws h.measured.wf
  exact ⟨h.measured.close rules.laws rules.sources,
    h.typed.of_rows (fun _ mem source => before_measures source mem) more.wf.wellFormed more.quiet.adds.nodes,
    h.values.measures rules.laws h.measured.wf.wellFormed⟩

theorem entry (rules : SiteRules src) {sig : EntrySig (siteStateSetting src)}
    (arr : EntryArrival (siteStateSetting src) sig a) :
    ∃ v, SitePoint row alive (stateAtEntry _ sig).readMeasures a (fun _ => True) v := by
  have m := StateProof.Measured.entry rules.laws arr
  refine ⟨_, m.close rules.laws rules.sources, ?_,
    (ReferentVersions.values_entry rules.laws arr (DescribeProof.raw_entry_state rules.laws arr.1) m.covered).measures
      rules.laws m.wf.wellFormed⟩
  intro f mem _ _ _ _ _ source
  cases RowsFrom.entry sig f (before_measures source mem) source

/-- The acts of an edge. -/
theorem acts (rules : SiteRules src) (h : SitePoint row alive s a prior v) {acts : List (Act (siteStateSetting src))}
    (edge : SiteEdge row id s acts a b prior out) :
    ∃ w, SitePoint row alive (siteActs s acts) b out w ∧ KeepsInputs s v w ∧
      ∀ n ∈ s.nodes, n ∈ (siteActs s acts).nodes := by
  obtain ⟨w, m, typed, keeps, values⟩ :=
    performs_measured rules.laws rules.cells edge.run edge.shape h.measured h.typed
  exact ⟨w, ⟨m, typed, values h.values edge.support⟩, keeps, performs_nodes rules.laws edge.run h.measured.wf.wellFormed⟩

/-- A join, over the input the arrival took. -/
theorem join (rules : SiteRules src) (h : SitePoint row alive s a prior v) {j : String} {i : Nat} {fork : SiteState src}
    {inputs : List (SiteState src)} (formed : joinFormed j fork inputs = true)
    (wfs : ∀ st ∈ inputs, st.WellFormed = true) (rooted : ∀ st ∈ inputs, st.knownRooted = true)
    (input : inputs[i]? = some s) (fresh : s.namesJoin j = false) :
    SitePoint row alive (Kernel.join _ j fork inputs).readMeasures (joinArrival a j i)
        (fun z => ∃ y, prior y ∧ CoversUnder _ s a y ∧ z = y.atJoin s a j i) (v.atJoin s a j i) ∧
      KeepsInputs s v (v.atJoin s a j i) ∧ ∀ n ∈ s.nodes, n ∈ (Kernel.join _ j fork inputs).readMeasures.nodes := by
  obtain ⟨facts, forms⟩ := fork_kept formed (List.mem_of_getElem? input)
  obtain ⟨m, keeps, _, contents⟩ := h.measured.joined rules.laws rules.cells rfl formed wfs input fresh facts forms rooted
  obtain ⟨_, _, _, _, _, _, k, first, take⟩ := join_input rules.laws formed wfs input fresh facts forms
    h.measured.covered h.measured.holds (constantsInStore_stores h.measured.stores rfl rfl) rules.cells rfl
    h.measured.typed h.measured.carried
  have parts := join_parts_wf rules.laws (wellFormed_iff.mp take.jwf)
  have sub : ∀ n ∈ s.nodes, n ∈ (Kernel.join _ j fork inputs).nodes :=
    fun n hn => parts.1.adds.nodes n (take.sub n hn)
  have more := readMeasures_more rules.laws m.wf
  have typed := h.typed.joined fresh take m.wf.wellFormed sub
  exact ⟨⟨m.close rules.laws rules.sources,
    typed.of_rows (fun _ mem source => before_measures source mem) more.wf.wellFormed more.quiet.adds.nodes,
    h.values.joined contents⟩, keeps, fun n hn => more.quiet.adds.nodes n (sub n hn)⟩

/-- A local invariant. Its use of the derivation is here alone. -/
theorem invariant (rules : SiteRules src) (h : SitePoint row alive s a prior v) {derive : SiteState src → Obligation → Bool}
    (sound : DerivesSound (siteStateSetting src) derive) {inv : LocalInvariant} (site : String)
    (apart : s.bindingsApart (Stated.rel inv.rel).names = true)
    (available : ReadsAvailable _ s a [.rel inv.rel] prior) (held : ReadsHeld _ s a (s.readsFor [.rel inv.rel]))
    (tracked : ClauseSelections s (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
      (TracksSelection row alive s)) :
    ∃ w, SitePoint row alive (State.localInvariant derive s inv site) a (FromInput s a prior) w ∧ KeepsInputs s v w ∧
      ∀ n ∈ s.nodes, n ∈ (State.localInvariant derive s inv site).nodes := by
  obtain ⟨w, m, keeps⟩ := h.measured.invariant rules.laws site sound apart available held
    fun u hu b y sel hy len => selected_of_tracked rules.laws h.measured.covered h.values (tracked u hu b y sel hy len)
  obtain ⟨quiet, wf⟩ := FormsProof.invariant_quiet rules.laws derive s inv site h.measured.wf.wellFormed
  have same : w.took = v.took := m.covered.1.trans h.measured.covered.1.symm
  exact ⟨w, ⟨m, (h.typed.took same).of_rows (RowsFrom.localInvariant derive s inv site) wf quiet.adds.nodes,
    h.values.kept h.measured.wf.wellFormed wf quiet.adds.nodes quiet.roots quiet.known keeps⟩, keeps,
    quiet.adds.nodes⟩

/-- A call that returned. -/
theorem returned (rules : SiteRules src) (h : SitePoint row alive s a prior v) {info : CallInfo (siteStateSetting src)}
    {params : List (RootEntry (siteRelSetting src))} {result : RootEntry (siteRelSetting src)}
    (formed : info.formedIn s = true) (done : CallReturned _ s info v a b params result)
    (args : ReturnArgs _ s info v params) (res : ResultEntry _ info result)
    (posts : PostconditionsAtReturn _ info (returnFrame _ params result a.store b.store b.history))
    (invs : InvariantsAtReturn _ info (returnFrame _ params result a.store b.store b.history))
    (cuts : ReturnCuts row alive s info v a b) :
    ∃ w, SitePoint row alive (callContinuation _ s info) b (FromCall s info a b result.held prior) w ∧
      KeepsInputs s v w ∧ ∀ n ∈ s.nodes, n ∈ (callContinuation _ s info).nodes := by
  obtain ⟨w, supply, m, keeps⟩ := h.measured.returned rules.laws formed done args res posts invs
  obtain ⟨adds, wf⟩ := callContinuation_wf rules.laws h.measured.wf formed
  have same : w.took = v.took := m.covered.1.trans (done.1.2.2.1.trans h.measured.covered.1.symm)
  exact ⟨w, ⟨m, (h.typed.took same).of_rows (RowsFrom.callContinuation s info) wf.wellFormed adds.nodes,
    supply.values h.measured rules.laws formed done args h.values cuts⟩, keeps, adds.nodes⟩

/-- Steps of other strands, which leave what the state reads. -/
theorem others (rules : SiteRules src) (h : SitePoint row alive s a prior v) (start : b.entry = a.entry)
    (place : b.place = a.place) (took : b.took = a.took) (away : Untouched _ s v a b) :
    SitePoint row alive s b prior v :=
  ⟨h.measured.others rules.laws start place took away, h.typed, ReferentVersions.values_untouched h.values away⟩

end SitePoint

end Kernel.SiteSteps
