module

public import Whitefoot.DescribeProof.ReferentVersions.ParameterRoots
public import Whitefoot.DescribeProof.SavedPlaces.Sources
public import Whitefoot.StateProof.Header.HeldPlaces

/-!
# Every target of a reference has a location in its root (#2263)

A write through a reference checks that the locations of its target name each
place it holds (`RangeSource.within`), which says nothing of a target that has
no location. No state has one: a target taken of another reference (a part, a
slice, the selected entries of a map) keeps the root, the conditions and the
choice of a target of that reference (`OwnSource`), so it has the locations of
that older reference, down to one formed of a root or saved by a header
(`target_located`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Extend StateProof.NamedPlaces StateProof.Locations
open DescribeProof DescribeProof.KnownReferents

section States

variable {σ : StateSetting} {S T : State σ} {t u : RefTarget}

/-- What a target was taken of. A saved location is one in the target's root,
and the reference it is a part of has a target of that root which each path that
selects this one selects. -/
def OwnSource (S : State σ) (t : RefTarget) : Prop :=
  (∀ l, t.capture = .saved l → l.root = t.root) ∧
    ∀ y, t.capture.parent? = some y → S.has y = true ∧
      ∃ u ∈ S.targetsOf S.nodes.length y, u.root = t.root ∧ u.choice = t.choice ∧ ∀ l ∈ u.cond, l ∈ t.cond

/-- Each target a state stores is taken of one the state has. -/
def Parented (S : State σ) : Prop := ∀ n ∈ S.nodes, ∀ t ∈ targetsIn n.kind, OwnSource S t

theorem OwnSource.direct (parent : t.capture.parent? = none) (saved : ∀ l, t.capture = .saved l → l.root = t.root) :
    OwnSource S t := ⟨saved, fun y hy => by rw [parent] at hy; cases hy⟩

theorem OwnSource.carried (wS : WF S) (wT : WF T) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (h : OwnSource S t) :
    OwnSource T t := by
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨has, u, hu, rest⟩ := h.2 y hy
  exact ⟨has_of_sub sub has, u, by rw [ClauseReads.targets_in wS.wellFormed wT.wellFormed sub has]; exact hu, rest⟩

/-- A state that stores no target but ones taken of the state before. -/
theorem Parented.grown (h : Parented S) (wS : WF S) (wT : WF T) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (s : Stores (OwnSource S) S T) : Parented T := fun n hn t ht => by
  rcases s n hn with old | new
  · exact (h n old t ht).carried wS wT sub
  · exact (new t ht).carried wS wT sub

/-- So is each target a reference value refers to. -/
theorem Parented.target (h : Parented S) {n : Nat} {x : String} : ∀ t ∈ S.targetsOf n x, OwnSource S t :=
  targetsVia_all h (fun l t own => ⟨own.1, fun y hy => by
    obtain ⟨has, u, hu, root, choice, cond⟩ := own.2 y hy
    exact ⟨has, u, hu, root, choice, fun k hk => List.mem_append_right _ (cond k hk)⟩⟩) (fun _ => true) n x

theorem has_of_target {n : Nat} {x : String} (ht : t ∈ S.targetsOf n x) : S.has (S.canon x) = true := by
  cases n with
  | zero => cases ht
  | succ n =>
    unfold State.targetsOf State.targetsVia at ht
    unfold State.has
    cases found : S.node? (S.canon x) with
    | none =>
      rw [found] at ht
      cases ht
    | some _ => rfl

theorem target_canon (wf : WF S) {x : String} (ht : t ∈ S.targetsOf S.nodes.length x) :
    t ∈ S.targetsOf S.nodes.length (S.canon x) := by
  rw [HeldReferences.targetsOf_canon _ (canon_of_has wf.wellFormed (has_of_target ht))]
  exact ht

/-- A target taken of a target of the reference `ref`. -/
theorem OwnSource.of_parent (wf : WF S) {ref : String} (ht : t ∈ S.targetsOf S.nodes.length ref)
    (root : u.root = t.root) (choice : u.choice = t.choice) (cond : ∀ l ∈ t.cond, l ∈ u.cond)
    (parent : u.capture.parent? = some (S.canon ref)) : OwnSource S u := by
  refine ⟨fun l eq => ?_, fun y hy => ?_⟩
  · rw [eq] at parent
    cases parent
  · rw [parent] at hy
    cases hy
    exact ⟨has_of_target ht, t, target_canon wf ht, root.symm, choice.symm, cond⟩

/-- An act stores no target but ones taken of the state before. -/
theorem stores_sources (wf : WF S) (h : Parented S) {a : Act σ} (formed : a.formedIn S = true) :
    Stores (OwnSource S) S (S.perform a) := by
  cases a with
  | form name root path ty extent =>
    exact stores_formRef _ _ _ _ _ _ fun t _ cap =>
      .direct (by rw [cap]; rfl) fun l eq => by rw [cap] at eq; cases eq
  | formRange name len root path ty sel e =>
    refine stores_formRange _ _ _ _ _ _ _ _ fun t hroot cap choice => ?_
    cases sel with
    | saved l => exact absurd formed (by simp [Act.formedIn])
    | element y way => exact absurd formed (by simp [Act.formedIn])
    | entries m s => exact absurd formed (by simp [Act.formedIn])
    | interval mode lo hi parent =>
      cases parent with
      | none => exact .direct (by rw [cap]; rfl) fun l eq => by rw [cap] at eq; cases eq
      | some parent =>
        simp only [Act.formedIn, Bool.and_eq_true] at formed
        obtain ⟨_, _, ⟨⟨nonempty, _⟩, _⟩, each⟩ := formed
        obtain ⟨u, hu⟩ : ∃ u, u ∈ S.targetsOf S.nodes.length parent := by
          cases eq : S.targetsOf S.nodes.length parent with
          | nil =>
            rw [eq] at nonempty
            cases nonempty
          | cons u us => exact ⟨u, List.mem_cons_self⟩
        have one := List.all_eq_true.1 each u hu
        obtain ⟨one, marks⟩ := Bool.and_eq_true_iff.1 one
        have none_ := (Bool.and_eq_true_iff.1 marks).1
        obtain ⟨one, empty⟩ := Bool.and_eq_true_iff.1 one
        obtain ⟨one, _⟩ := Bool.and_eq_true_iff.1 one
        obtain ⟨same, _⟩ := Bool.and_eq_true_iff.1 one
        refine .of_parent wf hu (hroot.trans (beq_iff_eq.1 same).symm)
          (choice.trans (Option.isNone_iff_eq_none.1 none_).symm) (fun l hl => ?_) (by rw [cap]; rfl)
        rw [List.isEmpty_iff.1 empty] at hl
        cases hl
    | _ => exact .direct (by rw [cap]; rfl) fun l eq => by rw [cap] at eq; cases eq
  | refPart name ref path ty =>
    refine stores_refPart _ _ _ _ _ fun t ht u hu => ?_
    unfold State.partTarget at hu
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hu
    have old := h.target t ht
    split
    · exact old
    · next cap => exact ⟨fun l eq => (by cases eq), fun y hy => old.2 y (by rw [cap]; exact hy)⟩
    · exact .of_parent wf ht rfl rfl (fun _ hl => hl) rfl
  | slice name len ref mode lo hi ty e =>
    refine stores_slice _ _ _ _ _ _ _ _ _ fun t ht u hu => ?_
    unfold State.sliceTarget at hu
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact .of_parent wf ht rfl rfl (fun _ hl => hl) rfl
  | entries name len map set ty e =>
    refine stores_entries _ _ _ _ _ _ _ fun t ht u hu => ?_
    unfold State.entriesTarget at hu
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact .of_parent wf ht rfl rfl (fun _ hl => hl) rfl
  | _ => exact stores_other _ id

theorem parented_perform (laws : StateLaws σ) (wf : WF S) (h : Parented S) {a : Act σ} (formed : a.formedIn S = true) :
    Parented (S.perform a) :=
  h.grown wf (perform_addsWF laws wf a formed).2 (perform_addsWF laws wf a formed).1.nodes (stores_sources wf h formed)

theorem parented_acts (laws : StateLaws σ) : ∀ {as : List (Act σ)} {S : State σ}, WF S → S.actsFormed as = true →
    Parented S → Parented (S.applyAll as)
  | [], _, _, _, h => h
  | a :: as, S, wf, formed, h => by
    obtain ⟨one, rest⟩ :=
      Bool.and_eq_true_iff.1 (show (a.formedIn S && (S.perform a).actsFormed as) = true from formed)
    exact parented_acts laws (as := as) (RootTypes.perform_wf laws wf one) rest (parented_perform laws wf h one)

theorem parented_join (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (each : ∀ s ∈ inputs, WF s ∧ Parented s) :
    Parented (join σ j fork inputs) := by
  have wfs := fun s hs => (each s hs).1
  have B := Bounds.formed_of laws formed
  have I := inputs_of laws formed wfs
  have wJ := (join_nodes laws formed wfs).1
  have sub : ∀ s ∈ inputs, ∀ n ∈ s.nodes, n ∈ (join σ j fork inputs).nodes := by
    obtain ⟨k, first, live, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) B.nonempty
    have G := G.trans (JoinStages.join_whole_grows j fork inputs)
    have made := JoinStages.joinVersions_made j inputs (joinedRoots (liveInputs σ inputs) first)
      (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
    exact fun s hs n hn => G.nodes.subset (made.nodes.subset
      ((base_kept B I wfs (first := first) (liveInputs σ inputs)).2.2.2.1 s hs n hn))
  obtain ⟨first, stores⟩ := stores_join (P := OwnSource (join σ j fork inputs)) j (fork := fork) B.nonempty
  intro n hn t ht
  rcases stores n hn with old | new
  · obtain ⟨s, hs, here⟩ := (base_kept B I wfs (first := first) (liveInputs σ inputs)).2.2.1 n old
    exact ((each s hs).2 n here t ht).carried (wfs s hs) wJ (sub s hs)
  · exact new t ht

theorem parented_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool) (wf : WF S) (h : Parented S)
    {hd : HeaderInfo} {nexts : List (State σ)} (formed : hd.formedIn S nexts = true) : Parented (header σ derives S hd) := by
  have ok := headerOk_of formed
  have made := headerSummaries_made laws wf ok
  obtain ⟨adds, wV⟩ := headerValues_wf laws derives wf ok
  have q := header_wf laws derives wV
  refine h.grown wf q.2 (fun n hn => q.1.adds.nodes n (adds.nodes n (made.rooted.adds.nodes n hn)))
    (stores_summaries derives S hd fun x _ l _ t root cap => ?_)
  rcases cap with cap | cap
  · exact .direct (by rw [cap]; rfl) fun l eq => by rw [cap] at eq; cases eq
  · refine .direct (by rw [cap]; rfl) fun l' eq => ?_
    rw [cap] at eq
    cases eq
    exact root.symm

theorem parented_entry (sig : EntrySig σ) : Parented (stateAtEntry σ sig) := fun n hn t ht => by
  rcases stores_entry (P := OwnSource (stateAtEntry σ sig)) sig (fun p _ _ t _ cap => by
    rcases cap with cap | ⟨m, cap⟩
    · exact .direct (by rw [cap]; rfl) fun l eq => by rw [cap] at eq; cases eq
    · exact .direct (by rw [cap]; rfl) fun l eq => by rw [cap] at eq; cases eq) n hn with old | new
  · cases old
  · exact new t ht

private theorem runLoc_root (l : HeaderLoc) (steps : List RangeStep) (mode : Option RangeMode) :
    (runLoc l steps mode).root = l.root := by
  unfold runLoc
  split <;> rfl

private theorem childLoc_root (l : HeaderLoc) (way : SPath) (number counted : Bool) :
    (childLoc l way number counted).root = l.root := by
  unfold childLoc
  split <;> rfl

/-- A target of a reference value has a location in its own root. -/
theorem target_located (wf : WF S) (h : Parented S) : ∀ {n : Nat} {x : String}, Enough S n x →
    ∀ t ∈ S.targetsOf S.nodes.length x, ∃ l ∈ S.locationsOf t x, l.root = t.root := by
  intro n
  induction n with
  | zero =>
    rintro _ ⟨_, _, _, _, _, lt⟩
    exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro x enough t ht
    have own := h.target t ht
    have hx := enough.has
    cases parent : t.capture.parent? with
    | none =>
      by_cases saved : ∃ l, t.capture = .saved l
      · obtain ⟨l, cap⟩ := saved
        exact ⟨l, locations_saved wf.wellFormed hx ht cap, own.1 l cap⟩
      · exact ⟨_, SavedInput.locations_direct wf.wellFormed hx ht parent fun l eq => saved ⟨l, eq⟩,
          runLoc_root _ _ _⟩
    | some y =>
      obtain ⟨hy, u, hu, root, choice, cond⟩ := own.2 y parent
      obtain ⟨l, hl, lroot⟩ := ih (parent_older wf.wellFormed enough t ht y parent) u hu
      have hl := SavedPlaces.locations_more wf.wellFormed (t' := t) hy choice.symm cond hl
      have lroot := lroot.trans root
      cases cap : t.capture with
      | element p way =>
        rw [cap] at parent
        cases parent
        exact ⟨_, locations_child wf.wellFormed hx ht cap hl lroot, (childLoc_root _ _ _ _).trans lroot⟩
      | interval mode lo hi p =>
        rw [cap] at parent
        obtain rfl : p = some y := parent
        exact ⟨_, locations_slice wf.wellFormed hx ht cap hl lroot, (runLoc_root _ _ _).trans lroot⟩
      | entries map set =>
        rw [cap] at parent
        cases parent
        refine ⟨runLoc l (Capture.entries y set).steps (Capture.entries y set).mode?,
          target_mem wf.wellFormed hx ht ?_, (runLoc_root _ _ _).trans lroot⟩
        simp only [one, cap, Capture.parent?]
        exact List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, beq_iff_eq.2 lroot⟩, rfl⟩
      | _ =>
        rw [cap] at parent
        cases parent

/-- What a write through a reference checks of its places (`heldWithin`) is
never void. -/
theorem write_located (wf : WF S) (h : Parented S) {ref : String} (ht : t ∈ S.targetsOf S.nodes.length ref) :
    (S.writeSource (S.locationsOf t) t.root ref).locs.isEmpty = false := by
  obtain ⟨l, hl, root⟩ := target_located wf h (enough_of_has (has_of_target ht)) t (target_canon wf ht)
  have mem : l ∈ (S.writeSource (S.locationsOf t) t.root ref).locs := List.mem_filter.2 ⟨hl, beq_iff_eq.2 root⟩
  cases eq : (S.writeSource (S.locationsOf t) t.root ref).locs with
  | nil =>
    rw [eq] at mem
    cases mem
  | cons => rfl

end States

variable {R : Reader} {src : SourceProgram}

theorem states_parented (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} (state : R.stateAt src p = some st) : Parented st := by
  refine (RootTypes.code_induction (acceptedCodeFormed R src accepts reads) (fun _ st => Parented st)
    (fun p _ st here came => ?_) p st state).2.2
  have wfs : ∀ q s, stateAt (R.symbolic src) (R.derives src) q = some s → WF s := fun q s hs =>
    wellFormed_iff.1 (Formed.accepted_wellFormed R src accepts reads laws q s hs)
  have done : ∀ {s : State (R.setting src)}, WF s → Parented s → RootTypes.Measured s st → Parented st := fun w g m =>
    (m (fun t => WF t ∧ Parented t)
      (fun _ h => ⟨(readMeasures_more laws h.1).wf, h.2.grown h.1 (readMeasures_more laws h.1).wf
        (readMeasures_more laws h.1).quiet.adds.nodes (stores_readMeasures _)⟩) ⟨w, g⟩).2
  cases into : SymCode.into (R.symbolic src) p with
  | entry sig =>
    rw [into] at came
    obtain ⟨formed, m⟩ := came
    exact done (entry_nodes laws formed).2 (parented_entry sig) m
  | step q acts =>
    rw [into] at came
    obtain ⟨s, hs, g, formed, m⟩ := came
    exact done (RootTypes.applyAll_wf laws (wfs q s hs) formed) (parented_acts laws (wfs q s hs) formed g) m
  | join j fk ins =>
    rw [into] at came
    obtain ⟨fs, sts, joined, each, m⟩ := came
    have all : ∀ s ∈ sts, WF s ∧ Parented s := by
      intro s hs
      obtain ⟨y, hy, t, ht, g, formed, rfl⟩ := each s hs
      exact ⟨RootTypes.applyAll_wf laws (wfs _ t ht) formed, parented_acts laws (wfs _ t ht) formed g⟩
    exact done (join_nodes laws joined fun s hs => (all s hs).1).1 (parented_join laws joined all) m
  | header q acts hd =>
    rw [into] at came
    obtain ⟨n, s, hs, g, formed, hh, m⟩ := came
    have w := RootTypes.applyAll_wf laws (wfs q s hs) formed
    exact done (header_nodes laws (R.derives src) w hh).1
      (parented_header laws (R.derives src) w (parented_acts laws (wfs q s hs) formed g) hh) m
  | continuation q before info after =>
    rw [into] at came
    obtain ⟨s, hs, g, h1, h2, h3, m⟩ := came
    have w := RootTypes.applyAll_wf laws (wfs q s hs) h1
    have call := callContinuation_wf laws w h2
    exact done (RootTypes.applyAll_wf laws call.2 h3) (parented_acts laws call.2 h3
      ((parented_acts laws (wfs q s hs) h1 g).grown w call.2 call.1.nodes (stores_call _ info))) m
  | invariant q acts inv site =>
    rw [into] at came
    obtain ⟨s, hs, g, formed, m⟩ := came
    have w := RootTypes.applyAll_wf laws (wfs q s hs) formed
    have quiet := RootTypes.invariant_quiet laws (R.derives src) w inv site
    exact done quiet.2 ((parented_acts laws (wfs q s hs) formed g).grown w quiet.2 quiet.1.adds.nodes
      (stores_invariant (R.derives src) _ inv site)) m

end Kernel.ReferentVersions
