module

public import Whitefoot.DescribeProof.HeldReferences.Header
public import Whitefoot.DescribeProof.ReferentVersions.CreatedOperands

/-! # Evaluated operands at a loop summary (#2263)

Recover just the initial offsets from the selected physical path. In
particular the check for the number of entries covers its map, even
when the path through the holder ends before reaching the map. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing ClauseReads DescribeProof.HeldReferences

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w : SValuation} {r x : String} {ls : List HeaderLoc}
  {t : RefTarget} {g : Held} {ty target : σ.Ty} {base : Place}

theorem CaptureFields.of_summary (laws : StateLaws σ) {memo : List (String × Option Held)}
    {types : String → Option σ.Ty} {store : Store}
    (plain : t.projection = none) (noParent : t.capture.parent? = none)
    (source : SourceAt memo types store none base ty target t g) :
    CaptureFields σ ty t.path base (some g) := by
  have below : ∀ parent z p, parentIn memo t.projection base = some parent →
      KnownAt σ memo store base ty parent t.path z → z.covers p = true → FieldsAt σ ty t.path base p := by
    intro parent z p atBase known over
    exact FieldsAt.saved plain (leadsTo_of laws atBase known over (fun c eq => by rw [plain] at eq; cases eq))
  rw [plain] at below
  intro other eq p member
  cases Option.some.inj eq
  cases g with
  | owned => exact source.elim
  | range b es ks =>
    obtain ⟨_, _, _, parent, atBase, ⟨z, known, over⟩, _, each⟩ := source
    exact (below parent z _ atBase known over).below (each p member).1
  | ref q ks =>
    obtain rfl := List.mem_singleton.mp member
    rcases source with ⟨_, _, parent, atBase, selected⟩ |
        ⟨_, _, _, parent, atBase, ⟨z, known, over⟩, _⟩ |
        ⟨_, _, _, _, parent, atBase, test⟩ | ⟨_, _, _, _, cap, _⟩
    · have src : SourceOf t base none parent := .inl ⟨plain, [], (Option.some.inj atBase).symm⟩
      obtain ⟨_, _, past⟩ := selected_past laws src selected
      have found := past []
      rw [List.append_nil] at found
      exact FieldsAt.past plain found
    · exact below parent z _ atBase known over
    · have covers := option_any_mono (g := fun x : Place => x.covers p) (fun x hx =>
        (Bool.and_eq_true_iff.mp
          (show numberAt σ store false t.path.isEmpty parent (pathTy σ ty t.path) (.ref p ks) p x = true from hx)).1) test
      obtain ⟨z, known, over⟩ := knownAt_of (path := t.path) (memo' := memo) (fun _ _ => rfl) covers
      exact below parent z _ atBase known over
    · rw [cap] at noParent
      cases noParent

theorem OperandTarget.summary (laws : StateLaws σ) (A : Arrived E I h)
    (formed : h.formedIn E nexts = true) (cover : CoversUnder σ I a v) {l : HeaderLoc}
    (eq : t = h.target (headerBases E h) r l)
    (good : targetAt σ (headerSummaries E h) w a.store t g target = true) :
    OperandTarget (headerSummaries E h) w t g := by
  have made := headerSummaries_made laws (wellFormed_iff.mp A.wE) (headerOk_of formed)
  have bases := headerBases_made (wellFormed_iff.mp A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  have proj : t.projection = (headerSummaries E h).projectionOf t.root := by
    rw [eq]
    exact (HeaderArrived.projection_known A.wE bases.wf.wellFormed bases.rooted.known l.root).trans
      (HeaderArrived.projection_known A.wE wf made.rooted.known l.root).symm
  have noParent : t.capture.parent? = none := by
    rw [eq]
    change (if l.plain then Capture.plain else .saved l).parent? = none
    split <;> rfl
  obtain ⟨p, ver, baseTy, hp, hv, _, ht, source⟩ := sourceAt_of_targetAt (v' := w)
    (memo := evalAll σ w (headerSummaries E h)) (tyOf := (headerSummaries E h).tyOf) good
    (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  refine ⟨?_, ?_⟩
  · rintro q ks rfl
    exact Bool.eq_false_iff.mp (SourceAt.ref_kind source)
  intro d formal mode
  have none_ : (headerSummaries E h).projectionOf t.root = none := by
    simp [State.projectionOf, formal, mode, guard]
  rw [none_] at source proj
  refine ⟨proj, ?_⟩
  intro base ty atBase type
  cases Option.some.inj (hp.symm.trans atBase)
  obtain ⟨ev, et, root, typed, same⟩ := summary_root laws A.wE formed hv
  cases Option.some.inj (same.symm.trans ht)
  obtain ⟨iv, input, current⟩ := A.typed _ _ _ root typed
  have prior : I.formal? t.root = some d := by
    rw [← JoinCovered.formal_same A.wI wf (made.rooted.known.trans A.known.symm)]
    exact formal
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 _ (mem_of_lookup _ input)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [prior] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
  have entry : E.formal? t.root = some d := by
    rw [← JoinCovered.formal_same A.wE wf made.rooted.known]
    exact formal
  rw [Iterations.formal?_known A.wE] at entry
  have has := has_of_isVer ((wellFormed_iff.mp A.wE).known _ (mem_of_lookup _ entry)).entry
  have sameTy := parts.entryTy.trans (parts.verTy.symm.trans current)
  rw [tyOf_cases A.wE A.wI A.sub (.inl has)] at sameTy
  rw [tyOf_cases A.wE wf made.rooted.adds.nodes (.inl has)] at type
  cases Option.some.inj (sameTy.symm.trans type)
  refine ⟨CaptureFields.of_summary laws proj noParent source, ?_⟩
  intro _ ref parent
  rw [noParent] at parent
  cases parent


/-- A summary can drop the selection only for a binding that is invalid
at this arrival. Keep that distinction for reads from the binding. -/
theorem summary_operands (laws : StateLaws σ) (A : Arrived E I h)
    (formed : h.formedIn E nexts = true) (cover : CoversUnder σ I a v)
    (holds : SummaryHolds σ E h w a) (listed : (r, ls) ∈ h.summaries)
    (mem : (r, x) ∈ (headerSummaries E h).roots) :
    OperandAt (headerSummaries E h) w x ∧
      ∀ p, a.place r = some p → σ.refValid a.history p.root = true →
        ChosenOperand (headerSummaries E h) w x := by
  have wf := (headerSummaries_made laws (wellFormed_iff.mp A.wE) (headerOk_of formed)).wf.wellFormed
  obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).done r ls listed
  have name : x = HeaderSummary.versionName h r := D.root (r, x) mem rfl
  have shared : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x =
      (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r) := by
    rw [name]
    exact ReadKey.targetsOf_node wf (node?_mem D.version).1
  have same : contentIn (evalAll σ w (headerSummaries E h)) x =
      contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r) := by
    rw [name]
    exact node_content wf w (node?_mem D.version).1
  have check := List.all_eq_true.mp (show summaryAgreement σ E h w a = true from holds) (r, ls) listed
  dsimp only [Id.run, pure, bind] at check
  cases atRoot : a.place r with
  | none => simp [atRoot] at check
  | some p =>
  cases stored : a.store.get? p with
  | none => simp [atRoot, stored] at check
  | some actual =>
  cases typed : (headerSummaries E h).tyOf (h.summaryName r) with
  | none => simp [atRoot, stored, typed] at check
  | some refTy =>
  cases refers : σ.referent refTy with
  | none => simp [atRoot, stored, typed, refers] at check
  | some ty =>
  cases held : sameHeld (some actual) (contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r)) with
  | false => simp [atRoot, stored, typed, refers, held] at check
  | true =>
  cases live : σ.refValid a.history p.root with
  | false =>
    simp only [atRoot, stored, typed, refers, held, live, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true] at check
    refine ⟨?_, ?_⟩
    · intro g content
      left
      rw [shared]
      exact List.isEmpty_iff.mp check.1
    · intro z eq valid
      cases Option.some.inj eq
      rw [live] at valid
      cases valid
  | true =>
    obtain ⟨g, _, _, read, _, _, tg, one, good⟩ := summary_agrees holds listed atRoot live
    cases Option.some.inj (stored.symm.trans read)
    have hit : tg ∈ ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length
        (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w (headerSummaries E h))) := by
      rw [one]
      exact List.mem_cons_self
    have targets : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r) =
        ls.map (h.target (headerBases E h) r) := ReadKey.targetsOf_node wf (node?_mem D.value).1
    rw [targets] at hit
    obtain ⟨l, _, eq⟩ := List.mem_map.mp (List.mem_filter.mp hit).1
    have chosen : ChosenOperand (headerSummaries E h) w x := by
      intro value content
      cases Option.some.inj ((sameHeld_eq held).trans (same.symm.trans content))
      rw [shared]
      exact ⟨tg, one, OperandTarget.summary laws A formed cover eq.symm good⟩
    exact ⟨chosen.atName, fun _ _ _ => chosen⟩

end Kernel.ReferentVersions
