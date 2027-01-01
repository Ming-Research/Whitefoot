module

public import Whitefoot.DescribeProof.ReferentVersions.EntryKept
public import Whitefoot.SyntaxProof.ReferentOperand
public import Whitefoot.DescribeProof.ReferentVersions.Entry

/-!
# Every state has a root for each parameter (#2199)

A parameter may be given another reference, but no act lets it leave its
scope (`Calm`), and a join, a header and a call keep the roots there are. So
the capture of each referent a state observes is read at a root the state
has (`parameter_roots`), also where the parameter no longer keeps the version
it was entered with. The comparison across another strand's change needs it.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend
open DescribeProof DescribeProof.KnownReferents

section States

variable {σ : StateSetting} {F : KnownReferents.Fixes} {st : State σ} {x : String}

theorem setRoot_some (st : State σ) (r ver : String) (h : (st.rootVer x).isSome = true) :
    ((st.setRoot r ver).rootVer x).isSome = true := by
  by_cases eq : x = r
  · subst eq
    rw [setRoot_rootVer_self]
    rfl
  · rw [setRoot_rootVer_ne _ ver eq]
    exact h

theorem added_some (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : (st.rootVer x).isSome = true) :
    ((st.addNode name k ty).rootVer x).isSome = true := by
  rw [addNode_rootVer]
  exact h

theorem through_some {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind} {ver : String}
    {region : State.ThroughSource} (h : (st.rootVer x).isSome = true) :
    ((st.writeThrough ref targets place wk ver region).rootVer x).isSome = true := by
  rw [writeThrough_eq]
  refine fold_keeps (P := fun T : State σ => (T.rootVer x).isSome = true) _ _ h fun s hs a _ => ?_
  obtain ⟨t, i⟩ := a
  unfold throughStep
  dsimp only
  split
  · split
    · exact setRoot_some _ _ _ (added_some _ _ _ _ (added_some _ _ _ _ hs))
    · exact hs
  · exact hs

/-- An act that does not let the root leave keeps it. -/
theorem perform_some (laws : StateLaws σ) (w : WF st) {a : Act σ} (formed : a.formedIn st = true)
    (stays : ∀ r, a = .leave r → x ≠ r) (plain : ∀ n k, a ≠ .constant n k) (h : (st.rootVer x).isSome = true) :
    ((st.perform a).rootVer x).isSome = true := by
  cases quiet : a.quiet with
  | true =>
    rw [(perform_quiet laws w a formed quiet).1.rootVer]
    exact h
  | false =>
    cases a with
    | constant n k => exact absurd rfl (plain n k)
    | declare y root v ver =>
      show ((st.declare y root v ver).rootVer x).isSome = true
      unfold State.declare
      dsimp only
      split
      · exact setRoot_some (st.addNode ver _ _) root ver (added_some _ _ _ _ h)
      · exact h
    | write root place wk ver =>
      show ((st.write root (place.canonical st.canon) (st.canonWrite wk) ver).rootVer x).isSome = true
      unfold State.write
      split
      · split
        · exact setRoot_some _ _ _ (added_some _ _ _ _ h)
        · exact h
      · exact h
    | through ref place wk ver => exact through_some h
    | atomic root ver ty site =>
      have grown : JoinStages.Grows
          { (st.addNode ver (.ver .base) ty).setRoot root ver with
            known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
          (st.atomicEntry root ver ty site) := by
        unfold State.atomicEntry
        dsimp only
        refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
        obtain ⟨c, i⟩ := a
        dsimp only
        split
        · exact JoinStages.addRead_grows _ _ _ _ _ _
        · exact JoinStages.Grows.refl _
      refine (congrArg Option.isSome (HeaderSummary.rootVer_of_roots grown.roots x)).trans ?_
      exact setRoot_some (st.addNode ver _ _) root ver (added_some _ _ _ _ h)
    | leave root =>
      exact (congrArg Option.isSome (StateProof.lookup_filter_ne root x (stays root rfl) st.roots)).trans h
    | _ => simp [Act.quiet] at quiet

/-- The state has a root for each referent it observes and for the referent's
parameter. -/
def HasParams (F : KnownReferents.Fixes) (st : State σ) : Prop :=
  ∀ e ∈ F.known, ∀ x, x = e.1 ∨ x = e.2.parameter → (st.rootVer x).isSome = true

theorem HasParams.quiet {T : State σ} (h : HasParams F st) (q : Quiet st T) : HasParams F T := fun e he x hx => by
  rw [q.rootVer]
  exact h e he x hx

theorem calm_params (laws : StateLaws σ) (w : WF st) {a : Act σ} (calm : Calm F a) (formed : a.formedIn st = true)
    (h : HasParams F st) : HasParams F (st.perform a) := by
  intro e he x hx
  refine perform_some laws w formed (fun r eq => ?_) (fun n k eq => ?_) (h e he x hx)
  · subst eq
    have off := show ¬ F.passed r ∧ (∀ e ∈ F.known, e.1 ≠ r) ∧
      (∀ e ∈ F.known, e.2.parameter ≠ r) ∧ ¬ F.stays r from calm
    rcases hx with rfl | rfl
    · exact off.2.1 e he
    · exact off.2.2.1 e he
  · subst eq
    exact calm

theorem walks_params (laws : StateLaws σ) {as : List (Act σ)} (walks : KnownReferents.Walks F as) :
    ∀ {st : State σ}, WF st → st.actsFormed as = true → HasParams F st → HasParams F (st.applyAll as) := by
  refine walks.each (motive := fun as => ∀ {st : State σ}, WF st → st.actsFormed as = true → HasParams F st →
    HasParams F (st.applyAll as)) (fun _ _ h => h) (fun a as c ih => ?_) (fun b d as c p ih => ?_)
    (fun x r v ver as _ ih => ?_) fun before x r v ver as _ ih0 ih => ?_
  · intro st w formed h
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 (show (a.formedIn st && (st.perform a).actsFormed as) = true from formed)
    exact ih (RootTypes.perform_wf laws w one) rest (calm_params laws w c one h)
  · intro st w formed h
    obtain ⟨one, rest⟩ :=
      Bool.and_eq_true_iff.1 (show (b.formedIn st && (st.perform b).actsFormed (d :: as)) = true from formed)
    obtain ⟨two, rest⟩ :=
      Bool.and_eq_true_iff.1
        (show (d.formedIn (st.perform b) && ((st.perform b).perform d).actsFormed as) = true from rest)
    have first := RootTypes.perform_wf laws w one
    refine ih (RootTypes.perform_wf laws first two) rest fun e he x hx => ?_
    refine perform_some laws first two (fun r eq => ?_) (fun n k eq => ?_) (calm_params laws w c one h e he x hx)
    · obtain ⟨_, _, _, _, rfl, _⟩ := p
      cases eq
    · obtain ⟨_, _, _, _, rfl, _⟩ := p
      cases eq
  · intro st w formed h
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1
      (show ((Act.declare x r v ver).formedIn st && (st.perform (.declare x r v ver)).actsFormed as) = true from formed)
    refine ih (RootTypes.perform_wf laws w one) rest fun e he x hx => ?_
    exact perform_some laws w one (fun r eq => by cases eq) (fun n k eq => by cases eq) (h e he x hx)
  · intro st w formed h
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    have first := RootTypes.applyAll_wf laws w formed.1
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1
      (show ((Act.declare x r v ver).formedIn (st.applyAll before) &&
        ((st.applyAll before).perform (.declare x r v ver)).actsFormed as) = true from formed.2)
    rw [RootTypes.applyAll_append]
    refine ih (RootTypes.perform_wf laws first one) rest fun e he x hx => ?_
    exact perform_some laws first one (fun r eq => by cases eq) (fun n k eq => by cases eq) (ih0 w formed.1 h e he x hx)

theorem join_some (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (each : ∀ s ∈ inputs, (s.rootVer x).isSome = true) :
    ((join σ j fork inputs).rootVer x).isSome = true := by
  have B := Bounds.formed_of laws formed
  obtain ⟨k, first, live, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) B.nonempty
  have G := G.trans (JoinStages.join_whole_grows j fork inputs)
  obtain ⟨ver, at_⟩ := Option.isSome_iff_exists.1 (each first (List.mem_of_getElem? (JoinStages.mem_liveInputs live)))
  have there : (JoinStages.versionsOf j fork inputs first).rootVer x ≠ none := by
    refine JoinStages.joinVersions_keeps j inputs x _ _ fun none_ => ?_
    have common : (x, ver) ∈ commonRoots (liveInputs σ inputs) first :=
      List.mem_filter.2 ⟨mem_of_lookup _ at_, List.all_eq_true.2 fun p hp =>
        each p.2 (List.mem_of_getElem? (JoinStages.mem_liveInputs hp))⟩
    have some_ := ExitProof.lookup_isSome_of_mem common
    rw [show (commonRoots (liveInputs σ inputs) first).lookup x = none from none_] at some_
    cases some_
  rw [HeaderSummary.rootVer_of_roots G.roots x]
  exact Option.isSome_iff_ne_none.2 there

theorem header_some (laws : StateLaws σ) (derives : State σ → Obligation → Bool) (w : WF st) {h : HeaderInfo}
    {nexts : List (State σ)} (formed : h.formedIn st nexts = true) (root : (st.rootVer x).isSome = true) :
    ((header σ derives st h).rootVer x).isSome = true := by
  obtain ⟨_, wV⟩ := headerValues_wf laws derives w (headerOk_of formed)
  rw [(header_wf laws derives wV).1.rootVer]
  have reads := ClauseReads.headerReads laws derives w.wellFormed formed
  by_cases counter : ∃ b, h.counted = some b ∧ x = b.root
  · obtain ⟨b, counted, rfl⟩ := counter
    obtain ⟨_, shape, _⟩ := reads.counter b counted
    rw [shape.root]
    rfl
  · rw [reads.roots x fun b counted eq => counter ⟨b, counted, eq⟩]
    exact HeaderBinder.headerSummaries_hasRoot root

theorem call_some (laws : StateLaws σ) (w : WF st) {info : CallInfo σ} (formed : info.formedIn st = true)
    (h : (st.rootVer x).isSome = true) : ((callContinuation σ st info).rootVer x).isSome = true := by
  rw [(callContinuation_quiet laws w formed).1.rootVer]
  have written : ((callWritten σ st info).rootVer x).isSome = true := by
    unfold callWritten
    dsimp only
    refine fold_keeps (P := fun T : State σ => (T.rootVer x).isSome = true) _ _ h fun s hs a _ => ?_
    obtain ⟨⟨r, row⟩, i⟩ := a
    dsimp only
    exact through_some hs
  unfold callValued
  split
  · dsimp only
    refine fold_keeps (P := fun T : State σ => (T.rootVer x).isSome = true) _ _ written fun s hs a _ => ?_
    unfold storedStep
    split
    · split
      · exact setRoot_some _ _ _ (added_some _ _ _ _ hs)
      · exact hs
    · exact hs
  · exact written

end States

variable {R : Reader} {src : SourceProgram}

theorem states_params (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    ∀ f ∈ (R.source src).fns, p.fn = f.name → HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) st := by
  refine (RootTypes.code_induction (acceptedCodeFormed R src accepts reads)
    (fun p st => ∀ f ∈ (R.source src).fns, p.fn = f.name → HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) st)
    (fun p _ st here came f hf fn => ?_) p st state).2.2
  have wfs : ∀ q s, stateAt (R.symbolic src) (R.derives src) q = some s → WF s := fun q s hs =>
    wellFormed_iff.1 (Formed.accepted_wellFormed R src accepts reads laws q s hs)
  obtain ⟨sig0, entry, _⟩ := reads.entry f hf
  obtain ⟨i, mem⟩ := Formed.stated_entry reads here
  have I := (part_walks R src (source_walks R src accepts reads laws f hf) entry).1 _ (Formed.in_part reads hf mem fn)
  rw [Formed.into_entry (Formed.table_nodup R src reads) mem] at came
  have done : ∀ {s : State (R.setting src)}, WF s → HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) s →
      RootTypes.Measured s st → HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) st := fun w g m =>
    (m (fun t => WF t ∧ HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) t)
      (fun _ h => ⟨(readMeasures_more laws h.1).wf, h.2.quiet (readMeasures_more laws h.1).quiet⟩) ⟨w, g⟩).2
  cases i with
  | entry sig =>
    obtain ⟨formed, m⟩ := came
    have E : Enters (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) sig := I
    have q := entry_nodes laws formed
    refine done q.2 (HasParams.quiet ?_ q.1) m
    rintro ⟨r, d⟩ known y hy
    rw [E.known, (entryRoots_shape formed).known] at known
    obtain ⟨⟨x, ty, isRef⟩, listed, eq⟩ := List.mem_map.1 known
    obtain ⟨param, isTrue⟩ := List.mem_filter.1 listed
    obtain rfl : isRef = true := isTrue
    cases eq
    have param := List.mem_reverse.1 param
    rcases hy with rfl | rfl
    · show ((entryRoots (R.setting src) sig).rootVer (referentName x)).isSome = true
      rw [entryRoots_rootVer_ref formed param]
      rfl
    · show ((entryRoots (R.setting src) sig).rootVer y).isSome = true
      rw [entryRoots_rootVer_param formed param]
      rfl
  | step q acts =>
    obtain ⟨s, hs, g, formed, m⟩ := came
    exact done (RootTypes.applyAll_wf laws (wfs q s hs) formed) (walks_params laws I.2 (wfs q s hs) formed (g f hf I.1)) m
  | join j fk ins =>
    obtain ⟨fs, sts, joined, each, m⟩ := came
    have all : ∀ s ∈ sts, WF s ∧ HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) s := by
      intro s hs
      obtain ⟨y, hy, t, ht, g, formed, rfl⟩ := each s hs
      exact ⟨RootTypes.applyAll_wf laws (wfs _ t ht) formed,
        walks_params laws (I y hy).2 (wfs _ t ht) formed (g f hf (I y hy).1)⟩
    exact done (join_nodes laws joined fun s hs => (all s hs).1).1
      (fun e he x hx => join_some laws joined fun s hs => (all s hs).2 e he x hx) m
  | header q acts hd =>
    obtain ⟨n, s, hs, g, formed, hh, m⟩ := came
    have w := RootTypes.applyAll_wf laws (wfs q s hs) formed
    have g := walks_params laws I.1.2 (wfs q s hs) formed (g f hf I.1.1)
    exact done (header_nodes laws (R.derives src) w hh).1
      (fun e he x hx => header_some laws (R.derives src) w hh (g e he x hx)) m
  | continuation q before info after =>
    obtain ⟨s, hs, g, h1, h2, h3, m⟩ := came
    have w := RootTypes.applyAll_wf laws (wfs q s hs) h1
    have g := walks_params laws I.2.1 (wfs q s hs) h1 (g f hf I.1)
    have call := (callContinuation_wf laws w h2).2
    have called : HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) (callContinuation (R.setting src) (s.applyAll before) info) :=
      fun e he x hx => call_some laws w h2 (g e he x hx)
    exact done (RootTypes.applyAll_wf laws call h3) (walks_params laws I.2.2 call h3 called) m
  | invariant q acts inv site =>
    obtain ⟨s, hs, g, formed, m⟩ := came
    have w := RootTypes.applyAll_wf laws (wfs q s hs) formed
    have quiet := RootTypes.invariant_quiet laws (R.derives src) w inv site
    exact done quiet.2 ((walks_params laws I.2 (wfs q s hs) formed (g f hf I.1)).quiet quiet.1) m

/-- A state of a function that has its parameters' roots has one for the
parameter of each referent it observes, which stands for no referent itself. -/
theorem params_there (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {st : State (R.setting src)} (wf : WF st) (known : st.known = knownOf R src f)
    (has : HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) st) :
    ∀ r d, st.formal? r = some d → ParameterRoot st d := by
  intro r d formal
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have names := KnownReferents.known_param reads hf entry (EntryRows.entry_formed accepts reads hf entry)
  rw [KnownReferents.formal_known wf, known] at formal
  have mem := StateProof.mem_of_lookup _ formal
  obtain ⟨ver, root⟩ := Option.isSome_iff_exists.1 (has (r, d) mem _ (.inr rfl))
  refine ⟨⟨ver, StateProof.mem_of_lookup _ root⟩, ?_⟩
  rw [KnownReferents.formal_known wf, known]
  cases other : (knownOf R src f).lookup d.parameter with
  | none => rfl
  | some e =>
    have named : d.parameter = referentName e.parameter := (names _ (StateProof.mem_of_lookup _ other)).2
    have own : referentBinding d.parameter = none := (FormsProof.params_own reads hf _ (names _ mem).1).1
    rw [named, referentBinding_referentName] at own
    cases own

theorem parameter_roots (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    ∀ r d, st.formal? r = some d → ParameterRoot st d := by
  obtain ⟨i, mem⟩ := Formed.stated_entry reads state
  rw [Formed.symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  have name : p.fn = f.name := Formed.part_named R src reads hf _ mem
  obtain ⟨wf, known⟩ := known_state accepts reads laws state hf name
  exact params_there accepts reads hf wf known (states_params accepts reads laws state f hf name)

/-- Each referent a state at a point observes has a version there. -/
theorem state_versions (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} (state : R.stateAt src p = some st) {r : String} {d : FormalReads}
    (formal : st.formal? r = some d) : (st.rootVer r).isSome = true := by
  obtain ⟨i, mem⟩ := Formed.stated_entry reads state
  rw [Formed.symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  have name : p.fn = f.name := Formed.part_named R src reads hf _ mem
  obtain ⟨wf, known⟩ := known_state accepts reads laws state hf name
  rw [KnownReferents.formal_known wf, known] at formal
  exact states_params accepts reads laws state f hf name (r, d) (StateProof.mem_of_lookup _ formal) _ (.inl rfl)

/-- The state each list of acts starts in has the parameters' roots, the one
after a call too. -/
theorem start_params (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ WF st ∧ HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) st := by
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R src mem
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  obtain ⟨inTable, inNexts, inStarts⟩ := part_walks R src (source_walks R src accepts reads laws g hg) entry
  have wfs : ∀ q s, stateAt (R.symbolic src) (R.derives src) q = some s → WF s := fun q s hs =>
    wellFormed_iff.1 (Formed.accepted_wellFormed R src accepts reads laws q s hs)
  have plain : ∀ {q : SPt} {as : List (Act (R.setting src))}, q.fn = g.name →
      (p, some st, acts) = (q, stateAt (R.symbolic src) (R.derives src) q, as) →
      ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ WF st ∧ HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) st := by
    intro q as here e
    obtain ⟨ep, e⟩ := Prod.mk.inj e
    obtain ⟨eq, _⟩ := Prod.mk.inj e
    exact ⟨g, hg, (congrArg SPt.fn ep).trans here, wfs q st eq.symm, states_params accepts reads laws eq.symm g hg here⟩
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := inTable t ht
    obtain ⟨p', into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ => exact plain I.1 (List.mem_singleton.1 hx)
    | header q as h => exact plain I.1.1 (List.mem_singleton.1 hx)
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact plain (I y hy).1 e.symm
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · exact plain I.1 e
      obtain ⟨_, _, _, _, placed, table, _⟩ := RootTypes.part_placed R src accepts reads laws hg
      rw [table] at ht
      obtain ⟨last, hl⟩ := placed.stated _ ht
      obtain ⟨s, hs, _, hb, hi, _⟩ := placed.came ht hl
      have e : (p, some st, acts) = (q, (stateAt (R.symbolic src) (R.derives src) q).map
          (fun t => callContinuation _ (t.applyAll before) info), after) := List.mem_singleton.1 hx
      rw [hs, Option.map_some] at e
      obtain ⟨ep, e⟩ := Prod.mk.inj e
      obtain ⟨es, _⟩ := Prod.mk.inj e
      have w := RootTypes.applyAll_wf laws (wfs q s hs) hb
      have params := walks_params laws I.2.1 (wfs q s hs) hb (states_params accepts reads laws hs g hg I.1)
      rw [Option.some.inj es]
      exact ⟨g, hg, (congrArg SPt.fn ep).trans I.1, (callContinuation_wf laws w hi).2,
        fun e he x hx => call_some laws w hi (params e he x hx)⟩
  · exact plain (inNexts n hn y hy).1 e
  · exact plain (inStarts s hs).1 e

/-- The same on the way through a list of acts. -/
theorem transfer_has (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ f ∈ (R.source src).fns, WF (st.applyAll pre) ∧ (st.applyAll pre).known = knownOf R src f ∧
      HasParams (sourceFixes (R.params src) (R.source src) (R.stateParams src) f) (st.applyAll pre) := by
  obtain ⟨f, hf, name, wf, has⟩ := start_params accepts reads laws listed
  have walks := (transfer_walks (G := sourceFixes (R.params src) (R.source src) (R.stateParams src)) reads (source_walks R src accepts reads laws) hf
    listed name).take pre.length
  rw [show (pre ++ post).take pre.length = pre by simp] at walks
  have formed := transfers_formed R src accepts reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨w, good⟩ := good_along (G := sourceFixes (R.params src) (R.source src) (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf p st (pre ++ post) pre post listed name rfl
  exact ⟨f, hf, w, good.known, walks_params laws walks wf formed.1 has⟩

theorem transfer_params (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∀ r d, (st.applyAll pre).formal? r = some d → ParameterRoot (st.applyAll pre) d := by
  obtain ⟨f, hf, w, known, has⟩ := transfer_has accepts reads laws listed
  exact params_there accepts reads hf w known has

/-- Each referent observed at a cut has a version there. -/
theorem transfer_versions (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) {r : String} {d : FormalReads}
    (formal : (st.applyAll pre).formal? r = some d) : ((st.applyAll pre).rootVer r).isSome = true := by
  obtain ⟨_, _, w, known, has⟩ := transfer_has accepts reads laws listed
  rw [KnownReferents.formal_known w, known] at formal
  exact has (r, d) (StateProof.mem_of_lookup _ formal) _ (.inl rfl)

end Kernel.ReferentVersions
