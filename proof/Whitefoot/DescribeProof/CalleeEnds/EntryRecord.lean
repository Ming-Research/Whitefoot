module

public import Whitefoot.DescribeProof.ClauseReads.Joined
public import Whitefoot.DescribeProof.ClauseReads.RootsKept
public import Whitefoot.DescribeProof.KnownReferents.Proved

/-!
# What a function's entry records stays in each of its states (part L8, #2189)

The state at a function's entry has a version of each parameter and of each
reference parameter's referent. Every later state of the function has the
nodes of these versions still, whatever the body assigns to the parameter,
and a version of each of these roots, since no act lets one leave scope
(`recorded_states`). So a state that covers an arrival keeps the activation's
entry in the sense of `EntryKept` (`entry_kept`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open RootTypes (Measured)
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {F : Fixes}

/-- A root that no act lets leave scope: a binding that stays, or a parameter's
referent. -/
def Fixes.Lasting (F : Fixes) (r : String) : Prop := F.stays r ∨ ∃ e ∈ F.known, e.1 = r

/-- The state has the nodes of `E` and a version of each lasting root. -/
structure Recorded (F : Fixes) (E st : State σ) : Prop where
  wf : WF st
  nodes : NodesKept E st
  roots : ∀ r, F.Lasting r → (st.rootVer r).isSome = true

theorem Recorded.next {E st T : State σ} (h : Recorded F E st) (w : WF T) (kept : NodesKept st T)
    (roots : ∀ r, F.Lasting r → (st.rootVer r).isSome = true → (T.rootVer r).isSome = true) : Recorded F E T :=
  ⟨w, fun x n hx => kept x n (h.nodes x n hx), fun r lasting => roots r lasting (h.roots r lasting)⟩

theorem Recorded.quiet {E st T : State σ} (h : Recorded F E st) (q : QuietWF st T) : Recorded F E T :=
  h.next q.2 q.1.adds.kept fun r _ some_ => by
    rw [q.1.rootVer r]
    exact some_

theorem Recorded.measured (hl : StateLaws σ) {E a b : State σ} (m : Measured a b) (h : Recorded F E a) :
    Recorded F E b :=
  m (Recorded F E) (fun _ h => h.quiet ⟨(readMeasures_more hl h.wf).quiet, (readMeasures_more hl h.wf).wf⟩) h

/-! ## The acts -/

/-- An act that reads no constant and lets no lasting root leave. -/
def Spares (F : Fixes) (act : Act σ) : Prop :=
  (∀ name k, act ≠ .constant name k) ∧ ∀ r, F.Lasting r → act ≠ .leave r

theorem calm_spares {act : Act σ} (calm : Calm F act) : Spares F act := by
  refine ⟨fun name k eq => ?_, fun r lasting eq => ?_⟩
  · subst eq
    exact calm
  · subst eq
    obtain ⟨_, away, _, stays⟩ : ¬ F.passed r ∧ (∀ e ∈ F.known, e.1 ≠ r) ∧
      (∀ e ∈ F.known, e.2.parameter ≠ r) ∧ ¬ F.stays r := calm
    rcases lasting with stay | ⟨e, he, eq⟩
    · exact stays stay
    · exact away e he eq

theorem Walks.spares {as : List (Act σ)} (h : Walks F as) : ∀ act ∈ as, Spares F act := by
  induction h with
  | nil => exact fun _ mem => by cases mem
  | calm c _ ih =>
    intro act mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact calm_spares c
    · exact ih act mem
  | pair c p _ ih =>
    intro act mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact calm_spares c
    · rcases List.mem_cons.1 mem with rfl | mem
      · obtain ⟨_, _, _, _, rfl, _⟩ := p
        exact ⟨(fun _ _ eq => nomatch eq), fun _ _ eq => nomatch eq⟩
      · exact ih act mem

theorem versioned {st : State σ} {r : String} {ty : σ.Ty} (h : st.rootTyOf r = some ty) :
    (st.rootVer r).isSome = true := by
  obtain ⟨ver, found, _⟩ := RootTypes.rootTyOf_ver h
  exact Option.isSome_iff_exists.2 ⟨ver, found⟩

/-- A root has a version after an act that reads no constant and does not let it
leave. -/
theorem versioned_act (hl : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (hf : act.formedIn st = true)
    {r : String} (some_ : (st.rootVer r).isSome = true) (named : ∀ name k, act ≠ .constant name k)
    (here : act ≠ .leave r) : ((st.perform act).rootVer r).isSome = true := by
  cases hq : act.quiet with
  | true =>
    rw [(perform_quiet hl w act hf hq).1.rootVer r]
    exact some_
  | false =>
    obtain ⟨old, hv⟩ := Option.isSome_iff_exists.1 some_
    obtain ⟨ty, ht⟩ := Writes.version_typed w hv
    have typed := RootTypes.rootTyOf_some hv ht
    cases act with
    | constant name k => exact absurd rfl (named name k)
    | declare x root v ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      have h := RootTypes.rootTyOf_declare w (x := x) (root := root) (fresh_name hf.1.1).new hf.2 r
      obtain ⟨t, given⟩ := tyOf_of_has (has_of_isVal hf.2)
      by_cases eq : r = root
      · rw [ite_eq_left eq, given] at h
        exact versioned h
      · rw [ite_eq_right eq, typed] at h
        exact versioned h
    | write root place wk ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      exact versioned ((RootTypes.rootTyOf_write w (fresh_name hf.1.1.1.1.1).new r).trans typed)
    | through ref place wk ver =>
      exact versioned ((RootTypes.rootTyOf_through w (Writes.through_formed w hf) r).trans typed)
    | atomic root ver t site =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      have h := RootTypes.rootTyOf_atomic hl w (site := site) (root := root) (ty := t) (fresh_name hf.1.1.1.1)
        (Option.isNone_iff_eq_none.1 hf.1.2) r
      by_cases eq : r = root
      · rw [ite_eq_left eq] at h
        exact versioned h
      · rw [ite_eq_right eq, typed] at h
        exact versioned h
    | leave root =>
      have ne : r ≠ root := fun eq => here (by rw [eq])
      have h := RootTypes.rootTyOf_leave st root r
      rw [ite_eq_right ne, typed] at h
      exact versioned h
    | _ => simp [Act.quiet] at hq

theorem Recorded.acts (hl : StateLaws σ) {E : State σ} : ∀ {as : List (Act σ)} {st : State σ}, Recorded F E st →
    (∀ act ∈ as, Spares F act) → st.actsFormed as = true → Recorded F E (st.applyAll as)
  | [], _, h, _, _ => h
  | act :: as, st, h, spares, hf => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (act.formedIn st && (st.perform act).actsFormed as) = true from hf)
    have mine := spares act List.mem_cons_self
    refine Recorded.acts hl (as := as) (st := st.perform act) ?_ (fun b hb => spares b (List.mem_cons_of_mem _ hb)) h2
    exact h.next (RootTypes.perform_wf hl h.wf h1) (RootTypes.keeps_act hl h.wf h1).nodes fun r lasting some_ =>
      versioned_act hl h.wf h1 some_ mine.1 (mine.2 r lasting)

/-! ## The other transfers -/

theorem Recorded.call (hl : StateLaws σ) {E st : State σ} (h : Recorded F E st) {info : CallInfo σ}
    (hf : info.formedIn st = true) : Recorded F E (callContinuation σ st info) := by
  have next := callContinuation_wf hl h.wf hf
  refine h.next next.2 next.1.kept fun r _ some_ => ?_
  obtain ⟨old, hv⟩ := Option.isSome_iff_exists.1 some_
  obtain ⟨ty, ht⟩ := Writes.version_typed h.wf hv
  exact versioned ((RootTypes.rootTyOf_call hl h.wf hf r).trans (RootTypes.rootTyOf_some hv ht))

theorem Recorded.header (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {E st : State σ}
    (h : Recorded F E st) {info : HeaderInfo} {nexts : List (State σ)} (hf : info.formedIn st nexts = true) :
    Recorded F E (Kernel.header σ derives st info) := by
  have ok := headerOk_of hf
  have made := headerSummaries_made hl h.wf ok
  obtain ⟨adds, wV⟩ := headerValues_wf hl derives h.wf ok
  have values : Recorded F E (headerValues σ derives st info) :=
    h.next wV (fun x n hx => adds.kept x n (made.rooted.adds.kept x n hx)) fun r _ some_ =>
      (RootsLive.headerValues_keeps hl derives h.wf.wellFormed hf).1.roots r some_
  exact values.quiet (header_wf hl derives wV)

/-- A join has a version of each root all its inputs have one of. -/
theorem Recorded.join (hl : StateLaws σ) {E : State σ} {j : String} {fork : State σ} {inputs : List (State σ)}
    (hf : joinFormed j fork inputs = true) (each : ∀ s ∈ inputs, Recorded F E s) :
    Recorded F E (Kernel.join σ j fork inputs) := by
  have hw := fun s hs => (each s hs).wf
  have B := Bounds.formed_of hl hf
  have I := inputs_of hl hf hw
  have wJ := wellFormed_iff.1 (joinExtends σ hl j fork inputs hf fun s hs => (hw s hs).wellFormed).1
  obtain ⟨k, first, live, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) B.nonempty
  have G := G.trans (JoinStages.join_whole_grows j fork inputs)
  have hfi : first ∈ inputs := List.mem_of_getElem? (JoinStages.mem_liveInputs live)
  have base := (base_kept B I hw (first := first) (liveInputs σ inputs)).2.2.2
  have made := JoinStages.joinVersions_made j inputs (joinedRoots (liveInputs σ inputs) first)
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
  have kept : NodesKept first (Kernel.join σ j fork inputs) :=
    kept_of_mem wJ fun n hn => G.nodes.subset (made.nodes.subset (base.1 first hfi n hn))
  refine (each first hfi).next wJ kept fun r lasting some_ => ?_
  obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 some_
  have common : (r, ver) ∈ commonRoots (liveInputs σ inputs) first :=
    List.mem_filter.2 ⟨mem_of_lookup _ hv, List.all_eq_true.2 fun p hp =>
      (each p.2 (List.mem_of_getElem? (JoinStages.mem_liveInputs (i := p.1) (s := p.2) hp))).roots r lasting⟩
  have there : (JoinStages.versionsOf j fork inputs first).rootVer r ≠ none :=
    JoinStages.joinVersions_keeps j inputs r _ _ (lookup_ne_none (x := r) (b := ver) _ common)
  rw [HeaderSummary.rootVer_of_roots G.roots r]
  exact Option.isSome_iff_ne_none.2 there

/-! ## The states of a function -/

theorem recorded_entry (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) (E : Enters F sig)
    (stays : ∀ r, F.stays r → r ∈ sig.params.map (·.1)) :
    Recorded F (entryRoots σ sig) (stateAtEntry σ sig) := by
  have q := RootTypes.entry_quiet hl hf
  refine ⟨(good_entry hl hf E).1, q.adds.kept, fun r lasting => ?_⟩
  rw [q.rootVer r]
  rcases lasting with stay | ⟨e, he, rfl⟩
  · obtain ⟨⟨x, ty, isRef⟩, hp, rfl⟩ := List.mem_map.1 (stays r stay)
    exact (congrArg Option.isSome (entryRoots_rootVer_param hf hp)).trans rfl
  · rw [E.known, (entryRoots_shape hf).known] at he
    obtain ⟨⟨x, ty, isRef⟩, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨hp, isRef'⟩ := List.mem_filter.1 hp
    cases (show isRef = true from isRef')
    exact (congrArg Option.isSome (entryRoots_rootVer_ref hf (List.mem_reverse.1 hp))).trans rfl

variable {R : Reader} {src : SourceProgram}

/-- The state of each point of an accepted program's function has what the
function's entry records: the versions the parameters and their referents have
there, and a version of each of these roots. -/
theorem recorded_states (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {f : SourceFn} (hf : f ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry f = some sig) :
    ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → p.fn = f.name →
      Recorded (sourceFixes (R.stateParams src) f) (entryRoots (R.setting src) sig) st := by
  intro p st h
  refine (RootTypes.code_induction (acceptedCodeFormed R src accepts reads)
    (fun p st => p.fn = f.name →
      Recorded (sourceFixes (R.stateParams src) f) (entryRoots (R.setting src) sig) st)
    (fun p _ st h came fn => ?_) p st h).2.2
  obtain ⟨i, mem⟩ := stated_entry reads h
  have I := (part_walks R src (source_walks R src accepts reads laws f hf) entry).1 _ (in_part reads hf mem fn)
  have into := into_entry (table_nodup R src reads) mem
  rw [into] at came
  cases i with
  | entry sig' =>
    obtain ⟨g, hg, named, entry'⟩ := ClauseReads.entry_declared reads into
    rw [same_of_nodup_map reads.functionKeys g hg f hf (named.symm.trans fn)] at entry'
    obtain rfl := Option.some.inj (entry.symm.trans entry')
    obtain ⟨sig', entry', _, params, _⟩ := reads.entry f hf
    obtain rfl := Option.some.inj (entry.symm.trans entry')
    exact (recorded_entry laws came.1 I fun r stay => params ▸ stay).measured laws came.2
  | step q acts =>
    obtain ⟨s, _, hP, hf', m⟩ := came
    exact ((hP I.1).acts laws I.2.spares hf').measured laws m
  | join j fk ins =>
    obtain ⟨fs, sts, hj, each, m⟩ := came
    refine (Recorded.join laws hj fun s hs => ?_).measured laws m
    obtain ⟨x, hx, t, _, hP, hf', rfl⟩ := each s hs
    exact (hP (I x hx).1).acts laws (I x hx).2.spares hf'
  | header q acts hd =>
    obtain ⟨n, s, _, hP, hf', hh, m⟩ := came
    exact (((hP I.1.1).acts laws I.1.2.spares hf').header laws _ hh).measured laws m
  | continuation q before info after =>
    obtain ⟨s, _, hP, h1, h2, h3, m⟩ := came
    exact ((((hP I.1).acts laws I.2.1.spares h1).call laws h2).acts laws I.2.2.spares h3).measured laws m
  | invariant q acts inv site =>
    obtain ⟨s, _, hP, hf', m⟩ := came
    have g := (hP I.1).acts laws I.2.spares hf'
    exact (g.quiet (RootTypes.invariant_quiet laws _ g.wf inv site)).measured laws m

/-! ## The activation's entry at an arrival -/

/-- No parameter's own root is a known referent. -/
theorem parameter_ordinary (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {f : SourceFn} (hf : f ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)}
    (at_ : stateAt (R.symbolic src) (R.derives src) p = some st) (fn : p.fn = f.name) {x : String}
    (param : x ∈ f.params) : st.formal? x = none := by
  obtain ⟨w, good⟩ := good_states (G := sourceFixes (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) p st at_ f hf fn
  rw [formal_known w, good.known]
  cases found : (sourceFixes (R.stateParams src) f).known.lookup x with
  | none => rfl
  | some d =>
    obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
    have named := known_param reads hf entry (RootTypes.entry_formed placed entry) _ (lookup_some_mem found)
    exact absurd named.2 (RootTypes.binding_no_referent reads hf (List.mem_append_left _ param) _)

/-- A state of a function that covers an arrival keeps the activation's entry. -/
theorem entry_kept (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {f : SourceFn} (hf : f ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry f = some sig) (formed : sig.formed = true) {p : SPt}
    {st : State (R.setting src)} (at_ : stateAt (R.symbolic src) (R.derives src) p = some st) (fn : p.fn = f.name)
    {a : ArrivalAt (R.setting src)} {v : SValuation} (cover : CoversUnder (R.setting src) st a v) :
    EntryKept (R.setting src) sig st a v := by
  intro x ty isRef hp
  obtain ⟨sig', entry', _, params, _⟩ := reads.entry f hf
  obtain rfl := Option.some.inj (entry.symm.trans entry')
  have param : x ∈ f.params := params ▸ List.mem_map.2 ⟨_, hp, rfl⟩
  have record := recorded_states accepts reads laws hf entry p st at_ fn
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (record.roots x (.inl param))
  have mem := mem_of_lookup _ found
  obtain ⟨n, vk, node, kind, typed⟩ : ∃ n vk, st.node? (entryVerName x) = some n ∧ n.kind = .ver vk ∧ n.ty = ty := by
    cases isRef with
    | false =>
      exact ⟨_, _, record.nodes _ _ (entry_node? formed hp
        (n := ⟨entryVerName x, .ver .base, ty⟩) (by simp [paramNodes])), rfl, rfl⟩
    | true =>
      obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 ((params_apart formed).2.2 _ hp).2
      exact ⟨_, _, record.nodes _ _ (entry_node? formed hp
        (n := ⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩) (by simp [paramNodes, hrty])), rfl, rfl⟩
  obtain ⟨place, placed, agree⟩ := cover.2.2.2.1 _ mem
  have agree : RootAgreement st (evalAll (R.setting src) v st) a.entry a.store x ver place := agree
  unfold RootAgreement at agree
  rw [parameter_ordinary accepts reads laws hf at_ fn param] at agree
  exact ⟨ver, place, mem, found, isVer_iff.2 ⟨n, vk, node, kind⟩,
    (Extend.tyOf_of_node? node).trans (congrArg some typed), placed, (agree.2.2 (Growing.has_of_node? node)).1⟩

end Kernel.DescribeProof.KnownReferents
