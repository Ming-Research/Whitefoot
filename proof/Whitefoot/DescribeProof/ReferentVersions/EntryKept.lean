module

public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.ReferencesSelect.JoinNames
public import Whitefoot.OwnProofs.StartBegun

/-!
# A parameter's own place along an activation (#2199)

Every state of a function has the entry version of each reference parameter
(`entries_there`), since no transfer drops a value. A declaration and an
atomic statement place a root whose entry version is not there, so no act of
the function places a parameter (`unplaced_entries`), also where the body
gives it another reference. So a run of an activation keeps where each
parameter is, and the store the activation began with (`traced_places`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend
open DescribeProof FormsProof DescribeProof.RootsLive

section States

variable {σ : StateSetting}

theorem join_nodes (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wf : ∀ s ∈ inputs, Extend.WF s) :
    Extend.WF (join σ j fork inputs) ∧ ∃ first ∈ inputs, Extend.NodesKept first (join σ j fork inputs) := by
  have B := Bounds.formed_of laws formed
  have I := Extend.inputs_of laws formed wf
  have wJ := Extend.wellFormed_iff.1 (joinExtends σ laws j fork inputs formed
    fun s hs => (wf s hs).wellFormed).1
  obtain ⟨k, first, live, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) B.nonempty
  have G := G.trans (JoinStages.join_whole_grows j fork inputs)
  have mem : first ∈ inputs := List.mem_of_getElem? (JoinStages.mem_liveInputs live)
  have base := (Extend.base_kept B I wf (first := first) (liveInputs σ inputs)).2.2.2
  have made := JoinStages.joinVersions_made j inputs (joinedRoots (liveInputs σ inputs) first)
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
  exact ⟨wJ, first, mem, KnownReferents.kept_of_mem wJ fun n hn =>
    G.nodes.subset (made.nodes.subset (base.1 first mem n hn))⟩

theorem header_nodes (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ}
    (wf : Extend.WF st) {h : HeaderInfo} {nexts : List (State σ)} (formed : h.formedIn st nexts = true) :
    Extend.WF (header σ derives st h) ∧ Extend.NodesKept st (header σ derives st h) := by
  have ok := Extend.headerOk_of formed
  have made := Extend.headerSummaries_made laws wf ok
  obtain ⟨adds, wV⟩ := Extend.headerValues_wf laws derives wf ok
  have q := Extend.header_wf laws derives wV
  exact ⟨q.2, fun x n hx => q.1.adds.kept x n (adds.kept x n (made.rooted.adds.kept x n hx))⟩

theorem entry_nodes (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    Extend.QuietWF (entryRoots σ sig) (stateAtEntry σ sig) := by
  have w := Extend.wellFormed_iff.1 (entryRoots_wellFormed laws formed)
  unfold stateAtEntry
  dsimp only
  have h0 := Extend.valuesFor_inv laws w
    ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
    (entryRoots σ sig).rootVer (some (entryUses σ sig))
  generalize (entryRoots σ sig).valuesFor
    ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
    (entryRoots σ sig).rootVer (some (entryUses σ sig)) = p at h0 ⊢
  obtain ⟨t, m⟩ := p
  have h1 := RootTypes.addMapped_fold h0.wf m .entry (fun i => s!"entry requirement {i}") sig.contract.requires
  have h2 := RootTypes.addMapped_fold h1.2 m .entry (fun i => s!"entry invariant {i}") (entryInvariants σ sig)
  exact ⟨(h0.quiet.trans h1.1).trans h2.1, h2.2⟩

/-- The state has the version each known parameter was entered with. -/
def HasEntries (known : List (String × FormalReads)) (st : State σ) : Prop :=
  ∀ e ∈ known, st.has (entryVerName e.2.parameter) = true

theorem HasEntries.kept {known : List (String × FormalReads)} {S T : State σ} (h : HasEntries known S)
    (nodes : Extend.NodesKept S T) : HasEntries known T := fun e mem => nodes.has (h e mem)

/-- No act places a parameter whose entry version the state has. -/
theorem unplaced_entries (laws : StateLaws σ) {known : List (String × FormalReads)} :
    ∀ {acts : List (Act σ)} {st : State σ}, Extend.WF st → st.actsFormed acts = true → HasEntries known st →
      ∀ e ∈ known, ∀ act ∈ acts, FormsProof.placed act ≠ some e.2.parameter
  | [], _, _, _, _, _, _, _, mem => by cases mem
  | act :: acts, st, wf, formed, there, e, he, x, hx => by
    have formed : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 formed
    rcases List.mem_cons.1 hx with same | later
    · rw [same]
      intro places
      have fresh : st.placementFresh e.2.parameter = true := by
        cases act with
        | declare _ root _ _ =>
          obtain rfl : root = e.2.parameter := Option.some.inj places
          simp only [Act.formedIn, Bool.and_eq_true] at one
          exact one.1.2
        | atomic root _ _ _ =>
          obtain rfl : root = e.2.parameter := Option.some.inj places
          simp only [Act.formedIn, Bool.and_eq_true] at one
          obtain ⟨⟨⟨⟨_, fresh⟩, _⟩, _⟩, _⟩ := one
          exact fresh
        | _ => cases places
      have gone := (placementFresh_parts fresh).2.1
      rw [there e he] at gone
      cases gone
    · exact unplaced_entries laws (Extend.perform_addsWF laws wf act one).2 rest
        (there.kept (Extend.perform_addsWF laws wf act one).1.kept) e he x later

/-- What a taken list of acts keeps, going back from one valuation it admits. -/
theorem unplaced_kept {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v) :
    (∃ v, prior v) ∧ b.entry = a.entry ∧
      ∀ r, (∀ act ∈ acts, FormsProof.placed act ≠ some r) → b.place r = a.place r := by
  induction acts generalizing st a prior with
  | nil => cases taken; exact ⟨some_, rfl, fun _ _ => rfl⟩
  | cons act acts ih =>
    obtain ⟨mid, inputs, first, rest⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨⟨w, from_⟩, entry', place'⟩ := ih rest
    obtain ⟨v, holds, covers, _⟩ := FormsProof.fromAct_keeps (FormsProof.from_one first w from_)
    obtain ⟨batch, _, one⟩ := FormsProof.prepare_one first v holds covers
    obtain ⟨entry, _, place⟩ := FormsProof.act_keeps one
    refine ⟨⟨v, holds⟩, entry'.trans entry, fun r none_ => ?_⟩
    exact (place' r fun x hx => none_ x (List.mem_cons_of_mem _ hx)).trans (place r (none_ act List.mem_cons_self))

end States

section Source

variable {R : Reader} {src : SourceProgram}

/-- The parameters the source fixes of a function, as its states know them. -/
abbrev knownOf (R : Reader) (src : SourceProgram) (f : SourceFn) : List (String × FormalReads) :=
  (KnownReferents.sourceFixes (R.params src) (R.source src) (R.stateParams src) f).known

theorem known_state (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} (state : R.stateAt src p = some st) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) (name : p.fn = f.name) : Extend.WF st ∧ st.known = knownOf R src f := by
  obtain ⟨wf, good⟩ := KnownReferents.good_states (G := KnownReferents.sourceFixes (R.params src) (R.source src) (R.stateParams src)) accepts reads
    laws (KnownReferents.source_sound accepts reads laws) (KnownReferents.source_walks R src accepts reads laws)
    p st state f hf name
  exact ⟨wf, good.known⟩

/-- Each state of a function has the entry version of each parameter it knows. -/
theorem entries_there (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    ∀ f ∈ (R.source src).fns, p.fn = f.name → HasEntries (knownOf R src f) st := by
  refine (RootTypes.code_induction (acceptedCodeFormed R src accepts reads)
    (fun p st => ∀ f ∈ (R.source src).fns, p.fn = f.name → HasEntries (knownOf R src f) st)
    (fun p _ st here came f hf fn => ?_) p st state).2.2
  have wfs : ∀ q s, stateAt (R.symbolic src) (R.derives src) q = some s → Extend.WF s := fun q s hs =>
    Extend.wellFormed_iff.1 (Formed.accepted_wellFormed R src accepts reads laws q s hs)
  have done : ∀ {s : State (R.setting src)}, Extend.WF s → HasEntries (knownOf R src f) s →
      RootTypes.Measured s st → HasEntries (knownOf R src f) st := fun w g m =>
    (m (fun t => Extend.WF t ∧ HasEntries (knownOf R src f) t)
      (fun t h => ⟨(Extend.readMeasures_more laws h.1).wf, h.2.kept (RootTypes.keeps_measures laws h.1).nodes⟩)
      ⟨w, g⟩).2
  have named : ∀ {q : SPt}, q ∈ (SymCode.into (R.symbolic src) p).incoming → q.fn = f.name := fun mem =>
    (ReferencesSelect.incoming_fn reads mem).trans fn
  generalize SymCode.into (R.symbolic src) p = i at came named
  cases i with
  | entry sig =>
    obtain ⟨formed, m⟩ := came
    have q := entry_nodes laws formed
    have known : knownOf R src f = (entryRoots (R.setting src) sig).known :=
      (known_state accepts reads laws here hf fn).2.symm.trans
        (m (fun t => Extend.WF t ∧ t.known = (entryRoots (R.setting src) sig).known)
          (fun t h => ⟨(Extend.readMeasures_more laws h.1).wf,
            (Extend.readMeasures_more laws h.1).quiet.known.trans h.2⟩) ⟨q.2, q.1.known⟩).2
    refine done q.2 ?_ m
    rintro ⟨r, d⟩ mem
    rw [known] at mem
    obtain ⟨x, ty, rty, param, referent, rfl⟩ := EntryArguments.known_param formed mem
    refine q.1.adds.kept.has ?_
    exact has_of_mem (entryRoots_node_of formed param
      (n := ⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩) (by simp [paramNodes, referent]))
  | step q acts =>
    obtain ⟨s, hs, g, hf', m⟩ := came
    have g := g f hf (named (by simp [Into.incoming, Into.deps]))
    exact done (RootTypes.applyAll_wf laws (wfs q s hs) hf') (g.kept (RootTypes.keeps_acts laws (wfs q s hs) hf').nodes) m
  | join j fk ins =>
    obtain ⟨fs, sts, joined, each, m⟩ := came
    have all : ∀ s ∈ sts, Extend.WF s ∧ HasEntries (knownOf R src f) s := by
      intro s hs
      obtain ⟨x, hx, t, ht, g, hf', rfl⟩ := each s hs
      have g := g f hf (named (List.mem_map.2 ⟨x, hx, rfl⟩))
      exact ⟨RootTypes.applyAll_wf laws (wfs _ t ht) hf', g.kept (RootTypes.keeps_acts laws (wfs _ t ht) hf').nodes⟩
    obtain ⟨w, first, mem, kept⟩ := join_nodes laws joined fun s hs => (all s hs).1
    exact done w ((all first mem).2.kept kept) m
  | header q acts hd =>
    obtain ⟨n, s, hs, g, hf', hh, m⟩ := came
    have g := g f hf (named (by simp [Into.incoming, Into.deps]))
    obtain ⟨w, kept⟩ := header_nodes laws (R.derives src) (RootTypes.applyAll_wf laws (wfs q s hs) hf') hh
    exact done w ((g.kept (RootTypes.keeps_acts laws (wfs q s hs) hf').nodes).kept kept) m
  | continuation q before info after =>
    obtain ⟨s, hs, g, h1, h2, h3, m⟩ := came
    have g := g f hf (named (by simp [Into.incoming, Into.deps]))
    have w := RootTypes.applyAll_wf laws (wfs q s hs) h1
    have call := Extend.callContinuation_wf laws w h2
    exact done (RootTypes.applyAll_wf laws call.2 h3)
      (((g.kept (RootTypes.keeps_acts laws (wfs q s hs) h1).nodes).kept call.1.kept).kept
        (RootTypes.keeps_acts laws call.2 h3).nodes) m
  | invariant q acts inv site =>
    obtain ⟨s, hs, g, hf', m⟩ := came
    have g := g f hf (named (by simp [Into.incoming, Into.deps]))
    have w := RootTypes.applyAll_wf laws (wfs q s hs) hf'
    have inv_ := RootTypes.invariant_quiet laws (R.derives src) w inv site
    exact done inv_.2 ((g.kept (RootTypes.keeps_acts laws (wfs q s hs) hf').nodes).kept inv_.1.adds.kept) m

/-! ## A step's list of acts is one of the code's -/

/-- Where a point with a state is among those another takes its state from,
the code lists the other. -/
theorem taking_listed (reads : R.Reads src) {p q : SPt} {i : Into (R.setting src) SPt} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = i) (takes : p ∈ i.incoming) (state : R.stateAt src p = some st) :
    (q, i) ∈ (R.symbolic src).table := by
  by_cases other : i = .step q []
  · subst other
    obtain rfl : p = q := by simpa [Into.incoming, Into.deps] using takes
    obtain ⟨i, mem⟩ := Formed.stated_entry reads state
    have here := (Formed.into_entry (Formed.table_nodup R src reads) mem).symm.trans into
    exact here ▸ mem
  · exact RootsLive.into_listed reads into other

theorem goes_listed (reads : R.Reads src) {p q : SPt} {acts : List (Act (R.setting src))} {st : State (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {out after : SValuation → Prop} (state : R.stateAt src p = some st)
    (goes : Arriving (R.symbolic src) (R.derives src) p acts st a out q b after) :
    (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) := by
  have listed : Formed.Listed (R.symbolic src).table (R.symbolic src).nexts (p, acts) := by
    cases goes with
    | step into =>
      exact .inl ⟨_, taking_listed reads into (by simp [Into.incoming, Into.deps]) state, List.mem_singleton.2 rfl⟩
    | join j fork inputs i into input =>
      exact .inl ⟨_, taking_listed reads into (List.mem_map.2 ⟨_, List.mem_of_getElem? input, rfl⟩) state,
        List.mem_of_getElem? input⟩
    | headerEnter h into =>
      exact .inl ⟨_, taking_listed reads into (by simp [Into.incoming, Into.deps]) state, List.mem_singleton.2 rfl⟩
    | headerNext e eacts h est into next entering =>
      have mem : (p, acts) ∈ ((R.symbolic src).nexts.lookup q).getD [] := next
      cases found : (R.symbolic src).nexts.lookup q with
      | none =>
        rw [found] at mem
        cases mem
      | some l =>
        rw [found] at mem
        exact .inr ⟨(q, l), Formed.mem_of_lookup _ _ _ found, mem⟩
    | invariant inv site into =>
      exact .inl ⟨_, taking_listed reads into (by simp [Into.incoming, Into.deps]) state, List.mem_singleton.2 rfl⟩
  have one := Formed.listed_transfer (R.symbolic src) (R.derives src) listed
  rw [show (statesOf (R.symbolic src) (R.derives src)).lookup p = some st from state] at one
  exact one

/-- After the acts of its edge, a step keeps the entry store and each place. -/
theorem goes_kept {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool} {p q : SPt}
    {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {out after : SValuation → Prop}
    (goes : Arriving c derives p acts st a out q b after) (some_ : ∃ v, after v) :
    (∃ v, out v) ∧ b.entry = a.entry ∧ b.place = a.place := by
  cases goes with
  | step => exact ⟨some_, rfl, rfl⟩
  | join =>
    obtain ⟨_, v, given, _⟩ := some_
    exact ⟨⟨v, given⟩, rfl, rfl⟩
  | headerEnter =>
    obtain ⟨_, v, given, _⟩ := some_
    exact ⟨⟨v, given⟩, rfl, rfl⟩
  | headerNext =>
    obtain ⟨_, v, given, _⟩ := some_
    exact ⟨⟨v, given⟩, rfl, rfl⟩
  | invariant =>
    obtain ⟨_, v, given, _⟩ := some_
    exact ⟨⟨v, given⟩, rfl, rfl⟩

/-! ## A call's return -/

/-- A return keeps where the parameters of the caller are, and the caller's
entry store. -/
theorem return_places (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) {p q : SPt}
    {a a1 a2 b : ArrivalAt (R.setting src)} {before args after : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after)
    (run : R.Run src q b after) {f : SourceFn} (hf : f ∈ (R.source src).fns) (name : p.fn = f.name) :
    b.entry = a.entry ∧ ∀ e ∈ knownOf R src f, b.place e.2.parameter = a.place e.2.parameter := by
  obtain ⟨T, u, state, given, _⟩ := know.covered _ _ _ run
  have formedIn := FormalsApart.formed_nexts know.formed state
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result _ into at_ taken returned _ _ _ rest =>
    rw [into] at formedIn
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    obtain ⟨⟨formedPre, formedCall⟩, formedPost⟩ := formedIn
    have there := entries_there accepts know.reads know.laws at_ f hf name
    have w := Extend.wellFormed_iff.1 (know.states _ _ at_)
    have grown := RootTypes.applyAll_wf know.laws w formedPre
    have call := Extend.callContinuation_wf know.laws grown formedCall
    have kept := there.kept (RootTypes.keeps_acts know.laws w formedPre).nodes
    obtain ⟨⟨v, from_⟩, entry2, place2⟩ := unplaced_kept rest ⟨u, given⟩
    obtain ⟨⟨v1, holds, covers, _⟩, _, _⟩ := from_
    obtain ⟨_, entry1, place1⟩ := unplaced_kept taken ⟨v1, holds⟩
    obtain ⟨entry, place, _⟩ : a1.sameBut a2 := (returned v1 holds covers).1.1
    refine ⟨entry2.trans (entry.trans entry1), fun e he => ?_⟩
    rw [place2 _ (unplaced_entries know.laws call.2 formedPost (kept.kept call.1.kept) e he), place,
      place1 _ (unplaced_entries know.laws w formedPre there e he)]

/-! ## An activation -/

variable {env : Env} {start : EntryStart} {received : start.Formed} {s : StrandId} {act : ActId}

/-- The machine at which an activation began, and the entry `e` it began at. -/
structure BeganWith (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) (ms : List (Machine SourcePt))
    (p : SPt) (a : ArrivalAt (R.setting src)) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (f : Frame SourcePt) (e : SPt) : Prop where
  sub : (m :: prior) <:+ ms
  ready : Ready m s f
  first : R.lastPoint src prior s f = none
  act_ : f.readAct = act
  fn : p.fn = (SPt.of f.point).fn
  into : ∃ sig, SymCode.into (R.symbolic src) e = .entry sig
  way : ∃ b last to_, R.StepWay src (fun _ _ => True) e b (fun _ => True) (SPt.of f.point) last to_
  entry : a.entry = m.store
  read : (R.reading src m prior s f).entry = m.store

theorem way_fn (reads : R.Reads src) {passes : SPt → ArrivalAt (R.setting src) → Prop} {p q : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.StepWay src passes p a before q b after) : p.fn = q.fn := by
  induction way with
  | here => rfl
  | last _ _ _ _ _ _ step _ => exact ReferencesSelect.step_fn reads step
  | more _ _ _ _ _ _ _ _ _ step _ _ _ ih => exact (ReferencesSelect.step_fn reads step).trans ih

/-- A way to a point of the machine that is no member's return has a step. -/
theorem way_steps {passes : SPt → ArrivalAt (R.setting src) → Prop} {p q : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.StepWay src passes p a before q b after) (plain : q.tag = "") :
    ∃ r c out, SymStep (R.symbolic src) (R.derives src) p a before r c out := by
  cases way with
  | here _ _ _ tagged _ => exact absurd plain tagged
  | last _ _ _ _ _ _ step _ => exact ⟨_, _, _, step⟩
  | more _ _ _ _ _ _ _ _ _ step _ _ _ => exact ⟨_, _, _, step⟩

/-- What a run of an activation keeps of its beginning: the store it began
with, and each parameter at the parameter's own binding. -/
theorem traced_places (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    {history ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env history) {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs) :
    ms <:+ history → (∃ m prior f e, BeganWith R src s act history p a m prior f e) ∧
      ∀ g ∈ (R.source src).fns, p.fn = g.name → ∀ e ∈ knownOf R src g,
        a.place e.2.parameter = some (Place.binding act e.2.parameter) := by
  induction trace with
  | entry ms p sig a into arrival _ begins =>
    intro within
    obtain ⟨m, prior, f, last, to_, sub, ready, arrives, first, act_, eq, way⟩ := begins
    have here : (m :: prior) <:+ history := sub.trans within
    obtain ⟨entry, places⟩ := EntryRows.first_places (execution_suffix _ m prior ex here) arrives first
    refine ⟨⟨m, prior, f, p, here, ready, first, act_, way_fn know.reads way, ⟨sig, into⟩, ⟨_, _, _, way⟩,
      by rw [eq]; exact entry, entry⟩, fun g hg _ e he => ?_⟩
    obtain ⟨sig', entry', _⟩ := know.reads.entry g hg
    have names := KnownReferents.known_param know.reads hg entry' (EntryRows.entry_formed accepts know.reads hg entry') e he
    rw [eq, places, EntryRows.parameter_place (FormsProof.params_own know.reads hg _ names.1).1, act_]
  | along ms p q a b before after earlier step run ih =>
    intro within
    obtain ⟨⟨m, prior, f, e, began⟩, places⟩ := ih within
    obtain ⟨acts, st, a', out, at_, taken, goes⟩ := FormsProof.arriving_of_step step
    obtain ⟨_, u, _, given, _⟩ := know.covered _ _ _ run
    obtain ⟨some_, entry2, place2⟩ := goes_kept goes ⟨u, given⟩
    obtain ⟨_, entry1, place1⟩ := unplaced_kept taken some_
    have formed := transfers_formed R src accepts know.reads _ _ _ (goes_listed know.reads at_ goes)
    have fn := ReferencesSelect.step_fn know.reads step
    refine ⟨⟨m, prior, f, e, began.sub, began.ready, began.first, began.act_, fn.symm.trans began.fn, began.into,
      began.way, entry2.trans (entry1.trans began.entry), began.read⟩, fun g hg name x hx => ?_⟩
    have there := entries_there accepts know.reads know.laws at_ g hg (fn.trans name)
    rw [place2, place1 _ (unplaced_entries know.laws (Extend.wellFormed_iff.1 (know.states _ _ at_)) formed there x hx)]
    exact places g hg (fn.trans name) x hx
  | returned ms p q a b before after a1 args a2 earlier back ended ih =>
    intro within
    obtain ⟨⟨m, prior, f, e, began⟩, places⟩ := ih within
    have run := traced_run (.returned ms p q a b before after a1 args a2 earlier back ended)
    have fn := ReferencesSelect.return_fn know.reads back
    obtain ⟨entry, kept⟩ : b.entry = a.entry ∧ ∀ g ∈ (R.source src).fns, p.fn = g.name → ∀ e ∈ knownOf R src g,
        b.place e.2.parameter = a.place e.2.parameter := by
      obtain ⟨_, _, _, into⟩ := return_into back
      obtain ⟨g0, hg0, name0, _⟩ := in_function know.reads into (by intro no; cases no)
      exact ⟨(return_places know accepts back run hg0 (fn.trans name0)).1, fun g hg name =>
        (return_places know accepts back run hg name).2⟩
    exact ⟨⟨m, prior, f, e, began.sub, began.ready, began.first, began.act_, fn.symm.trans began.fn, began.into,
      began.way, entry.trans began.entry, began.read⟩, fun g hg name x hx =>
        (kept g hg (fn.trans name) x hx).trans (places g hg (fn.trans name) x hx)⟩
  | later m ms p a inputs _ ih => exact fun within => ih ((List.suffix_cons _ _).trans within)
  | settles m prior f a inputs _ _ _ settle _ _ ih =>
    intro within
    obtain ⟨⟨m', prior', f', e, began⟩, places⟩ := ih within
    exact ⟨⟨m', prior', f', e, began.sub, began.ready, began.first, began.act_, began.fn, began.into, began.way,
      settle.1.trans began.entry, began.read⟩, fun g hg name x hx => by rw [settle.2.1]; exact places g hg name x hx⟩

/-! ## What the activation was given -/

variable {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The first machine of an activation of the source stands at the entry of a
function, and holds each reference it was given twice: at the parameter, and
where chapter 9 reads it for the whole activation. -/
theorem first_entered (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    {f : Frame SourcePt} (ready : Ready m s f) (source : R.InSource src f.point)
    (first : R.lastPoint src prior s f = none) :
    ∃ g ∈ (R.source src).fns, f.point = entryOf g ∧
      ∀ i j body, w.nodeOf f.point = some (i, j) → (R.bodies src)[i]? = some body →
        ∀ x t, (x, t, BindMode.ref) ∈ body.params → ∃ v, m.store.root? (.binding f.act x) = some v ∧
          m.store.root? (.binding f.act (entryName x)) = some v := by
  cases prior with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := first_start so.execution ready
    obtain ⟨sig, signature, _⟩ := h.base.entry.1
    obtain ⟨g, found, _⟩ := Option.bind_eq_some_iff.1 signature
    refine ⟨g, List.mem_of_find?_eq_some found, ?_, fun i j body node code x t param => ?_⟩
    · show (R.source src).entryPt = entryOf g
      simp only [Source.entryPt, found]
    · have reach := (h.runsAt free (newest_reached so.execution)).source
      have point := reach.1.2.2.2.2.2.2.2.2.2.1
      have same : (i, j) = (0, 0) := Option.some.inj (node.symm.trans point)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have checks := SeqRun.EntryChecks.of_realizes reach.1 reach.2.2.1 (Or.inr ⟨trivial, rfl⟩)
      have bound := StartState.bindings checks code
      obtain ⟨v, one, two, _⟩ := entry_pair bound.names bound.copies param
      have stored := StartState.store_eq (P := SourcePt) (R.started src start received)
      refine ⟨v, ?_, ?_⟩ <;> rw [stored]
      · exact bound.lookup one
      · exact bound.lookup two
  | cons made earlier =>
    have ex := (execution_tail so.execution).2
    have reach := newest_reached ex
    have runs := h.runsAt free reach
    have described : R.Described src env start (made :: earlier) := so.before _ (List.suffix_refl _)
    have lands := h.lands free so.execution
    cases first_origin lands so.execution ready first
    case inr delayed =>
      obtain ⟨_, _, path⟩ := delayed
      obtain ⟨_, _, _, _, _, _, _, _, _, rel, _, sub, row, _, _, _, bound⟩ :=
        EntryRows.clearing_received path lands so.execution ready.1
      have atRow := lands.earlier so.execution sub
      obtain ⟨g, hg, point, _⟩ := EntryRows.transfer_entry atRow covered (so.before _ sub) row
      refine ⟨g, hg, point, fun i j body node code x t param => ?_⟩
      obtain ⟨_, _, _, real⟩ := row.realized atRow
      obtain ⟨v, one, two⟩ := EntryArguments.entering_copies (i := i) (k := j)
        (.inr (.inr ⟨rel, rfl⟩)) real node code param
      exact ⟨v, bound.bindings.placed _ _ one, bound.bindings.placed _ _ two⟩
    rename_i began
    have bounds := (PlaceFrame.reached reach).2.2
    have finish : ∀ {k : StrandId} {st0 : Strand SourcePt} {c0 : Frame SourcePt} {callers : List (Frame SourcePt)}
        {store : Store} {events : List RowEvent} {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)},
        RanRow (R.started src start received) made k st0 c0 callers store events c → EntryRows.Entering c entry args →
        (∃ name, EntryOf (R.params src) (R.source src) c0.point.fn entry name) → f.point = entry →
        EntryRows.Bound m store f.act args → ∃ g ∈ (R.source src).fns, f.point = entryOf g ∧
          ∀ i j body, w.nodeOf f.point = some (i, j) → (R.bodies src)[i]? = some body →
            ∀ x t, (x, t, BindMode.ref) ∈ body.params → ∃ v, m.store.root? (.binding f.act x) = some v ∧
              m.store.root? (.binding f.act (entryName x)) = some v := by
      intro k st0 c0 callers store events c entry args row enters given same bound
      obtain ⟨g, hg, at_⟩ : ∃ g ∈ (R.source src).fns, entry = entryOf g := by
        obtain ⟨name, ⟨g, hg, at_, _⟩ | ⟨offset, t, there, kind, _⟩⟩ := given
        · exact ⟨g, hg, at_⟩
        · obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
          have none_ := (agrees.entered entry kind).2.2
          have some_ : ((R.source src).fn? f.point.fn).isSome = true := source
          rw [same, none_] at some_
          cases some_
      refine ⟨g, hg, same.trans at_, fun i j body node code x t param => ?_⟩
      obtain ⟨_, _, _, real⟩ := row.realized runs
      obtain ⟨v, one, two⟩ := EntryArguments.entering_copies (i := i) (k := j) enters real
        (by rw [← same]; exact node) code param
      refine ⟨v, ?_, ?_⟩ <;> rw [bound.stored]
      · exact bindArgs_lookup store f.act args bound.distinct one
      · exact bindArgs_lookup store f.act args bound.distinct two
    have begins := fun {k : StrandId} {st0 : Strand SourcePt} {c0 : Frame SourcePt} {callers : List (Frame SourcePt)}
        {store : Store} {events : List RowEvent} {c : Control SourcePt}
        (row : RanRow (R.started src start received) made k st0 c0 callers store events c)
        (enters : ¬ BeginsNone 0 c) =>
      have caller := Others.ready_plain runs row.ready
      have ⟨_, _, _, state⟩ := EntryRows.ready_state h.static covered described row.ready
        (SiteCode.has_of_ran h.contexts.sites caller row.ran)
      EntryCalls.row_begins h.accepts h.reads caller state (EntryRows.source_begins (ph := 0) caller enters row.ran)
    cases began with
    | call row stored valid =>
      have bound := EntryRows.row_bound runs row
        (EntryRows.row_distinct runs covered described row (.inl ⟨_, _, rfl⟩)
          (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain runs row.ready) row.ran))
        (fun mem => Nat.lt_irrefl _ (bounds.number _ mem)) stored valid
      obtain ⟨name, at_, _⟩ := begins row (by exact fun no => no)
      exact finish row (.inl ⟨_, _, rfl⟩) ⟨name, at_⟩ rfl bound
    | start row stored valid =>
      have bound := EntryRows.row_bound runs row
        (EntryRows.row_distinct runs covered described row (.inr (.inl ⟨_, _, _, rfl⟩))
          (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain runs row.ready) row.ran))
        (fun mem => Nat.lt_irrefl _ (bounds.child _ _ mem)) stored valid
      obtain ⟨name, at_, _⟩ := begins row (by exact fun no => no)
      exact finish row (.inr (.inl ⟨_, _, _, rfl⟩)) ⟨name, at_⟩ rfl bound

/-- The correspondence at the entry node alone, independent of a run. -/
def EntryRowsListed (w : Witness R) (src : SourceProgram) : Prop :=
  letI := R.bodyTypes src
  RegionReads.EntryRegionsListed (R.setting src) (R.cells src)
    ((R.source src).fns.filterMap fun g => ((R.stateParams src).entry g).map fun sig => (entryOf g, sig))
    w.nodeOf.node (R.bodies src) (R.functions src) (R.nodeStates src) w.views

/-- At the first reading, identify the entry copy of every formal
from the declared regions and the actual reference arguments. -/
theorem BeganWith.saved {p e : SPt} {a : ArrivalAt (R.setting src)}
    {m0 : Machine SourcePt} {prior0 : List (Machine SourcePt)} {f : Frame SourcePt}
    (began : BeganWith R src s act (m :: prior) p a m0 prior0 f e)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (endsAt : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) (point : f.point = entryOf g)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy}
    (node : w.nodeOf.node (entryOf g) = some (i, j)) (code : (R.bodies src)[i]? = some body)
    (view : viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o))
    (copies : ∀ x t, (x, t, BindMode.ref) ∈ body.params →
      m0.store.root? (.binding act (entryName x)) = m0.store.root? (.binding act x)) :
    ∀ r d, (knownOf R src g).lookup r = some d →
      m0.store.root? (.binding act (entryName d.parameter)) = m0.store.root? (.binding act d.parameter) := by
  intro r d found
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  have formed := EntryRows.entry_formed accepts reads hg entry
  have mem := StateProof.mem_of_lookup _ found
  have listed : knownOf R src g = (entryRoots (R.setting src) sig).known :=
    (KnownReferents.source_entry reads hg entry).known
  rw [listed] at mem
  obtain ⟨x, ty, rty, param, referent, rfl⟩ := EntryArguments.known_param formed mem
  have ends : RegionReads.SelectionsEnd (formalReads (R.setting src) sig x) = true := by
    obtain ⟨_, _, _, way⟩ := began.way
    obtain ⟨_, into⟩ := began.into
    have plain : f.point.caller = none := by
      rw [point]
      exact (Formed.entry_point g).2.1
    obtain ⟨_, _, _, step⟩ := way_steps way (by rw [SPt.of_plain plain])
    obtain ⟨st, state⟩ := symStep_state step
    obtain ⟨acts, listed⟩ := EntryArguments.edge_listed reads into (edge_of_step step) state
    obtain ⟨wf, known⟩ := known_state accepts reads laws state hg
      ((way_fn reads way).trans (began.fn.symm.trans name))
    refine endsAt _ st [] acts listed r _ ?_
    show st.formal? r = _
    rw [KnownReferents.formal_known wf, known]
    exact found
  obtain ⟨t, inBody, _⟩ := entries (entryOf g) sig
    (List.mem_filterMap.2 ⟨g, hg, by simp only [entry, Option.map_some]⟩) i j node body fn b n o code view
    x ty rty param referent ends
  exact copies x t inBody

/-- Where an activation began: its function's entry, the node chapter 9 reads
there, and each parameter's argument at both its names. -/
theorem began_row (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    {p e : SPt} {a : ArrivalAt (R.setting src)} {m0 : Machine SourcePt} {prior0 : List (Machine SourcePt)}
    {f : Frame SourcePt} (began : BeganWith R src s act (m :: prior) p a m0 prior0 f e) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) :
    f.point = entryOf g ∧ f.act = act ∧ Reaches (R.started src start received) env
        (Machine.start (R.started src start received)) m0 ∧
      ∃ i j body fn b n o, OwnWriteApart.NodeRow R w src m0 f i j body fn b n o ∧
        ∀ r d, (knownOf R src g).lookup r = some d → m0.store.root? (.binding act (entryName d.parameter)) =
          m0.store.root? (.binding act d.parameter) := by
  have so0 : DescribedSoFar (R := R) src env start received m0 prior0 := by
    rcases List.suffix_cons_iff.1 began.sub with eq | sub
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact so
    · exact soFar_before so sub
  have reach := newest_reached so0.execution
  have runs := h.runsAt free reach
  have plain := Others.ready_plain runs began.ready
  have at_ : f.point.fn = g.name := by
    have same := began.fn
    rw [SPt.of_plain plain] at same
    exact same.symm.trans name
  have source : R.InSource src f.point := by
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [at_, Formed.found_fn h.reads hg]
    rfl
  obtain ⟨g', hg', point, copies⟩ := first_entered h covered free so0 began.ready source began.first
  obtain rfl : g' = g := Formed.function_same h.reads hg' hg (by
    rw [← at_, point]
    exact (Formed.entry_point g').1.symm)
  have own : f.act = act := (Others.read_ready runs.toLandsAt began.ready).symm.trans began.act_
  obtain ⟨i, j, body, fn, b, n, o, K⟩ := OwnWriteApart.nodeRow_of runs (h.rowsApart free so0.inOrder) began.ready
  have node : w.nodeOf.node (entryOf g') = some (i, j) := by rw [← point]; exact K.node
  refine ⟨point, own, reach, i, j, body, fn, b, n, o, K,
    began.saved h.accepts h.reads h.laws h.ends (w := w) h.entries hg name point node K.code K.view ?_⟩
  intro x t inBody
  obtain ⟨v, one, two⟩ := copies i j body K.node K.code x t inBody
  rw [own] at one two
  exact two.trans one.symm

end Source

end Kernel.ReferentVersions
