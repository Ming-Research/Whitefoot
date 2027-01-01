module

public import Whitefoot.ChapterSettingProof.Rows
public import Whitefoot.DescribeProof.Expressions.RowsRan
public import Whitefoot.DescribeProof.Forms.AddedTaken
public import Whitefoot.OpProof.Selected
public import Whitefoot.SafetyProof.SiteTyping

/-!
# An edge a run takes, taken in a site's own state [PAR-1, OP-17, STATE-1]

What is proved of a run along an edge is proved of the ordinary steps
(`ActsTaken`). A site judges the edge along steps of its own, which add facts of
each operation (`siteActs`). So the run takes the site's steps too, with the
same new values (`performs_taken`): an act is taken alike in both states, and
the facts a site's step adds are true at the operands and the result the run
has (`RowsRan`). The states stay side by side, so a valuation the run admits of
the one state is one it admits of the other.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges DescribeProof.Formed SiteSteps
open DescribeProof (RowRan RowsRan acts_on)
open QuotientProof (silent undecided)
open SoloArgumentNames (Free)

variable {src : Source}

/-! ## What a run knows of its operations -/

/-- What the run knows of an operation whose facts a site records: the values of
its operands before the act and of its result after it. -/
def RowRun (st : SiteState src) (act : Act (siteStateSetting src)) (v w : SValuation) : Prop :=
  ∀ name r args ty occ row rt, act = .row name r args ty →
    readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ →
    occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) →
    silent occ.op rt = false → ∃ ws z, Performed st name r args ty occ row rt v w ws z

/-- Each operation whose facts a site records has the type its row gives the types of its
operands, as the source types it. -/
def ResultsTyped (st : SiteState src) (acts : List (Act (siteStateSetting src))) : Prop :=
  ∀ pre name r args ty post occ row rt, acts = pre ++ .row name r args ty :: post →
    readOccurrence (σ := siteStateSetting src) MT.ownedTy? (st.applyAll pre) r args = some occ →
    occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) →
    silent occ.op rt = false → ty = MT.owned rt

theorem ResultsTyped.tail {st : SiteState src} {act : Act (siteStateSetting src)}
    {acts : List (Act (siteStateSetting src))} (h : ResultsTyped st (act :: acts)) :
    ResultsTyped (st.perform act) acts := fun pre name r args ty post occ row rt eq =>
  h (act :: pre) name r args ty post occ row rt (congrArg (List.cons act) eq)

/-- The values a run knows of an operation are those of the row its types select. -/
theorem RowRan.run {st : SiteState src} {act : Act (siteStateSetting src)} {acts : List (Act (siteStateSetting src))}
    {v w : SValuation} (h : RowRan st act v w) (typed : ResultsTyped st (act :: acts)) : RowRun st act v w := by
  intro name r args ty occ row rt eq read selected loud
  obtain ⟨ws, z, count, operands, applied, holds⟩ := h name r args ty eq
  obtain ⟨spelled, targs, _⟩ := readOccurrence_spec read
  have table : (tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = some z := applied
  rw [eq] at holds
  exact ⟨ws, z, typed [] name r args ty acts occ row rt (by rw [eq]; rfl) read selected loud, count, operands,
    apply_selected selected (table_family table spelled targs), holds⟩

theorem reads_alike {s t : SiteState src} (h : FactsDiffer s t) (r : String) (args : List String) :
    readOccurrence (σ := siteStateSetting src) MT.ownedTy? t r args =
      readOccurrence (σ := siteStateSetting src) MT.ownedTy? s r args := by
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  rfl

/-- The run knows as much at the site's own state. -/
theorem RowRun.runs {s t : SiteState src} (h : FactsDiffer s t) {act : Act (siteStateSetting src)}
    (next : FactsDiffer (s.perform act) (t.perform act)) (shaped : Shaped act) {v w : SValuation}
    (run : RowRun s act v w) : Runs t act v w := by
  intro name r args ty occ row rt eq read selected loud _
  have unlike : Unlike name := by
    have names := shaped.names
    rw [eq] at names
    exact names
  refine ⟨unlike.ne, ?_⟩
  rw [reads_alike h] at read
  obtain ⟨ws, z, done⟩ := run name r args ty occ row rt eq read selected loud
  rw [eq] at next
  refine ⟨ws, z, done.result, done.count, fun x u mem => ?_, done.value, ?_⟩
  · have held := done.operands x u mem
    unfold OperandHolds at held ⊢
    rw [h.evalAll_eq v, h.canon, h.tyOf]
    exact held
  · rw [next.evalAll_eq w, next.canon]
    exact done.holds

/-! ## A step of the site beside an ordinary one -/

/-- A state covers what one that adds facts to it does. -/
theorem covers_fewer {σ : StateSetting} {P : Fact → Prop} {st st' : State σ} (h : AddsFacts P st st')
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st' a v) : CoversUnder σ st a v := by
  have keeps := h.keeps
  obtain ⟨_, rfl⟩ := h.shape
  exact ⟨covers.1, covers.2.1, covers.2.2.1, covers.2.2.2.1, fun f mem holds => covers.2.2.2.2 f (keeps f mem) holds⟩

/-- The facts a site's step adds have names of an operation's row. -/
theorem records_tabled {st : SiteState src} {act : Act (siteStateSetting src)} {f : Fact} (h : Records st act f) :
    Tabled f.id := by
  cases h with
  | row _ _ _ _ _ made =>
    cases made with
    | result => exact tabled_result _ _
    | application => exact tabled_application _ _

/-- After a site's step the states still differ in such facts alone. -/
theorem siteAct_beside {s t : SiteState src} (h : Differ Tabled s t) {act : Act (siteStateSetting src)}
    (ordinary : taken t act = act)
    (kept : ∀ name r args ty, act = .row name r args ty →
      siteRowFaults (siteStateParams src) rowDerives t r args = []) (shaped : Shaped act) :
    Differ Tabled (s.perform act) (siteAct t act) := by
  have next := h.perform act
  have adds := siteAct_adds t act
  rw [ordinary] at adds
  refine ⟨next.facts.trans (siteAct_differ kept fun name r args ty eq => ?_), fun f off => ?_⟩
  · have point := shaped.point
    rw [eq] at point
    exact point
  · refine Iff.trans ⟨fun mem => ?_, adds.keeps f⟩ (next.same f off)
    exact (adds.new f mem).resolve_right fun new => off (records_tabled new.2)

section Step

variable {P Q P' Q' : SValuation → Prop} {s t : SiteState src} {a b : ArrivalAt (siteStateSetting src)}
  {act : Act (siteStateSetting src)}

/-- What a run has where it comes to an act of an edge: the site's state beside
the ordinary one, and what the facts recorded so far are true by. -/
structure SiteBeside (P Q : SValuation → Prop) (s t : SiteState src) (a : ArrivalAt (siteStateSetting src)) : Prop where
  beside : Beside P Q s t a
  wellFormed : s.WellFormed = true
  siteFormed : t.WellFormed = true
  free : Free t
  typed : ∀ v, Q v → CoversUnder _ t a v → RowsTyped t v
  folds : (∃ v, Q v ∧ CoversUnder _ t a v) → StoresFold a

/-- **A site's step beside the ordinary one.** What the run then knows (`P'`, `Q'`)
is what comes of the act, and as much on the one side as on the other. -/
theorem SiteBeside.step (laws : StateLaws (siteStateSetting src)) (h : SiteBeside P Q s t a) (shaped : Shaped act)
    (formed : act.formedIn t = true)
    (kept : ∀ name r args ty, act = .row name r args ty →
      siteRowFaults (siteStateParams src) rowDerives t r args = [])
    (ordinary : taken t act = act) (fromP : ∀ w, P' w → FromAct s act a b P w)
    (fromQ : ∀ w, Q' w → FromAct t act a b Q w) (there : ∀ w, P' w → FromAct t act a b Q w → Q' w)
    (back : ∀ w, Q' w → FromAct s act a b P w → P' w)
    (run : ∀ v w, KeepsInputs s v w → P' w → CoversUnder _ (s.perform act) b w → RowRun s act v w) :
    SiteBeside P' Q' (s.perform act) (siteAct t act) b ∧
      ∀ v w, KeepsInputs t v w → Q' w → CoversUnder _ (t.perform act) b w → Runs t act v w := by
  have differ := h.beside.differ
  have formedS : act.formedIn s = true := (differ.facts.formedIn act).symm.trans formed
  have step := h.beside.step laws h.wellFormed h.siteFormed (b := b) shaped.site formedS
  have next := (differ.perform act).facts
  have adds := siteAct_adds t act
  have formedT : (taken t act).formedIn t = true := by rw [ordinary]; exact formed
  have recordsFormed := records_formed laws h.siteFormed formedT
  have wfT := (Identities.perform_ok laws h.siteFormed formed).2
  have runs : ∀ v w, KeepsInputs t v w → Q' w → CoversUnder _ (t.perform act) b w → Runs t act v w := by
    intro v w keeps from_ covers
    obtain ⟨there, covers⟩ := step.left w (fromQ w from_) covers
    have from_ := back w from_ there
    have keeps : KeepsInputs s v w := by
      unfold KeepsInputs at keeps ⊢
      rw [differ.facts.nodes, differ.facts.evalAll_eq v, differ.facts.evalAll_eq w] at keeps
      exact keeps
    exact (run v w keeps from_ covers).runs differ.facts next shaped
  -- The facts that the step records hold, and leave every recorded row typed.
  have settled : ∀ w, Q' w → CoversUnder _ (t.perform act) b w →
      CoversUnder _ (siteAct t act) b w ∧ RowsTyped (siteAct t act) w ∧ StoresFold b := by
    intro w from_ covers
    obtain ⟨v, batch, holds, covered, fresh, one, output⟩ := fromQ w from_
    have folds := h.folds ⟨v, holds, covered⟩
    have keeps : KeepsInputs t v w := by
      intro n mem
      have eq := output.1 n mem
      rw [evalAll_supply v t batch fresh] at eq
      exact eq
    have given := runs v w keeps from_ covers
    have typed := (h.typed v holds covered).took (FromAct.took (fromQ w from_) covered covers)
    obtain ⟨entry, constants⟩ := act_keepsConstants one
    have raw : CoversUnder _ (t.perform (taken t act)) b w := by rw [ordinary]; exact covers
    exact ⟨siteAct_covered raw (records_true laws h.siteFormed formedT h.free typed covered folds keeps raw given),
      siteAct_typed laws h.siteFormed formedT typed keeps raw given, storesFold_kept folds entry constants⟩
  rw [ordinary] at adds
  refine ⟨{
    beside := ⟨siteAct_beside differ ordinary kept shaped, fun w from_ covers => ?_, fun w from_ covers => ?_⟩
    wellFormed := (Identities.perform_ok laws h.wellFormed formedS).2
    siteFormed := siteAct_wf (by rw [ordinary]; exact wfT) recordsFormed
    free := free_from (siteAct_named t shaped.names) h.free
    typed := fun w from_ covers => (settled w from_ (covers_fewer adds covers)).2.1
    folds := fun ⟨w, from_, covers⟩ => (settled w from_ (covers_fewer adds covers)).2.2 }, runs⟩
  · obtain ⟨other, covers⟩ := step.right w (fromP w from_) covers
    have from_ := there w from_ other
    exact ⟨from_, (settled w from_ covers).1⟩
  · obtain ⟨other, covers⟩ := step.left w (fromQ w from_) (covers_fewer adds covers)
    exact ⟨back w from_ other, covers⟩

end Step

/-! ## A run along an edge -/

/-- What the run knows at the end of an edge it knows after the first act. -/
private theorem here_ran (laws : StateLaws (siteStateSetting src)) {act : Act (siteStateSetting src)}
    {acts : List (Act (siteStateSetting src))} {s : SiteState src} {b c : ArrivalAt (siteStateSetting src)}
    {P' out : SValuation → Prop} (wf : s.WellFormed = true) (formed : s.actsFormed (act :: acts) = true)
    (rest : ActsTaken _ (s.perform act) acts b c P' out)
    (ran : ∀ w, out w → CoversUnder _ (s.applyAll (act :: acts)) c w → RowsRan s (act :: acts) w)
    (typed : ResultsTyped s (act :: acts)) {v w : SValuation} (keeps : KeepsInputs s v w) (from_ : P' w)
    (covers : CoversUnder _ (s.perform act) b w) : RowRun s act v w := by
  simp only [State.actsFormed, Bool.and_eq_true] at formed
  obtain ⟨sub, wf'⟩ := Identities.perform_ok laws wf formed.1
  obtain ⟨u, last, covered, after⟩ := acts_on laws rest wf' formed.2 w from_ covers
  have known : RowRan s act u u := ran u last covered [] act acts rfl
  refine RowRan.run (known.kept (fun n mem => ?_) fun n mem => (after n mem).symm) typed
  exact ((keeps n mem).trans (Identities.keeps_down wf wf' sub after n mem)).symm

/-- **A run along an edge takes the site's steps along it.** It reaches the same
arrival, with the site's state beside the ordinary one there. What the run knows
of its operations is said at the end of the edge. -/
theorem performs_taken (laws : StateLaws (siteStateSetting src)) {acts : List (Act (siteStateSetting src))}
    {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)} {P out : SValuation → Prop}
    (run : ActsTaken _ s acts a b P out) :
    ∀ {t : SiteState src} {Q : SValuation → Prop}, SiteBeside P Q s t a → EdgeFormed t acts → Batch acts →
      (∀ w, out w → CoversUnder _ (s.applyAll acts) b w → RowsRan s acts w) → ResultsTyped s acts →
      ∃ out', Performs t acts a b Q out' ∧ SiteBeside out out' (s.applyAll acts) (siteActs t acts) b := by
  induction run with
  | nil s a P => exact fun {t Q} h _ _ _ _ => ⟨Q, .nil t a Q, h⟩
  | cons s act acts a b c P out one rest ih =>
    intro t Q h edge shaped ran typed
    have all := (edge_differ edge shaped h.beside.differ.facts).1
    have here : Shaped act := shaped act List.mem_cons_self
    have formed : act.formedIn t = true := edge.formed [] act acts rfl
    obtain ⟨next, runs⟩ := h.step laws (b := b) (P' := FromAct s act a b P) (Q' := FromAct t act a b Q) here formed
      (fun name r args ty eq => edge.kept [] name r args ty acts (by rw [eq]; rfl)) edge.ordinary (fun _ h => h)
      (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h) fun v w keeps from_ covers =>
        here_ran laws h.wellFormed all rest ran typed keeps from_ covers
    obtain ⟨out', performed, last⟩ := ih next edge.tail (fun x mem => shaped x (List.mem_cons_of_mem _ mem))
      (fun w holds covers => (ran w holds covers).tail) typed.tail
    exact ⟨out', edge.performs h.free (h.beside.takes here.site one)
      (fun v w _ keeps from_ covers => runs v w keeps from_ covers) performed, last⟩
  | known s act acts a b c P x value out isVal one rest ih =>
    intro t Q h edge shaped ran typed
    have all := (edge_differ edge shaped h.beside.differ.facts).1
    have here : Shaped act := shaped act List.mem_cons_self
    have formed : act.formedIn t = true := edge.formed [] act acts rfl
    have after := (h.beside.differ.perform act).facts
    have same : ∀ w, contentIn (evalAll _ w (t.perform act)) x = contentIn (evalAll _ w (s.perform act)) x :=
      fun w => by rw [after.evalAll_eq w]
    obtain ⟨next, runs⟩ := h.step laws (b := b) (P' := FromKnown s act a b P x value)
      (Q' := FromKnown t act a b Q x value) here formed
      (fun name r args ty eq => edge.kept [] name r args ty acts (by rw [eq]; rfl)) edge.ordinary (fun _ h => h.1)
      (fun _ h => h.1) (fun w known from_ => ⟨from_, (same w).trans known.2⟩)
      (fun w known from_ => ⟨from_, (same w).symm.trans known.2⟩) fun v w keeps from_ covers =>
        here_ran laws h.wellFormed all rest ran typed keeps from_ covers
    obtain ⟨out', performed, last⟩ := ih next edge.tail (fun x mem => shaped x (List.mem_cons_of_mem _ mem))
      (fun w holds covers => (ran w holds covers).tail) typed.tail
    have plain := edge.ordinary
    refine ⟨out', .known t act acts a b c Q x value out' ?_ h.free ?_ ?_ ?_ ?_, last⟩
    · rw [plain]
      exact formed
    · rw [plain, after.isVal]
      exact isVal
    · rw [plain]
      intro v holds covers
      obtain ⟨holds, covers⟩ := h.beside.left v holds covers
      obtain ⟨batch, fresh, taken, content⟩ := one v holds covers
      exact ⟨batch, by rw [h.beside.differ.facts.nodes]; exact fresh, h.beside.differ.taken here.site taken,
        (same _).trans content⟩
    · rw [plain]
      exact fun v w _ keeps from_ covers => runs v w keeps from_ covers
    · rw [plain]
      exact performed

/-- From one state both walks start side by side. -/
theorem SiteBeside.start {P : SValuation → Prop} {s : SiteState src} {a : ArrivalAt (siteStateSetting src)}
    (wf : s.WellFormed = true) (free : Free s) (typed : ∀ v, P v → CoversUnder _ s a v → RowsTyped s v)
    (folds : (∃ v, P v ∧ CoversUnder _ s a v) → StoresFold a) : SiteBeside P P s s a :=
  ⟨.refl P s a, wf, wf, free, typed, folds⟩

#print axioms performs_taken

end Kernel.SiteEdges
