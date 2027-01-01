module

public import Whitefoot.SiteRowTypes
public import Whitefoot.DescribeProof.MeasuredPoint
public import Whitefoot.DescribeProof.EdgeMeasures
public import Whitefoot.ChapterSettingProof.Parts

/-! # The measures the facts of a step read [STATE-1, OP-17]

A state is closed over the measures its facts read, so an arrival has to
type the content of each value that a fact with no condition measures. The
result facts of an operation measure nothing: their names have the types of
a row, and those have no measure. An application measures only what an
earlier fact of its operand measured. So the evidence for the ordinary act
is evidence for the whole step (`site_step`), and for a run of steps
(`performs_measured`). -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend QuotientProof OperationFacts L3

/-! ## Types with no measure -/

/-- A measure of a node whose type has none has no value. -/
theorem measure_none {σ : StateSetting} {st : State σ} (wf : st.WellFormed = true) {n : SNode σ}
    (mem : n ∈ st.nodes) {m : String} (unread : ∀ c, σ.measure n.ty m c = none)
    (memo : List (String × Option Held)) (entry now : Store) (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ st memo entry now history) (.measure (.name n.name) m) = none := by
  rw [rel_evalVal_measure]
  have w := wellFormed_iff.mp wf
  have look := frame_lookup memo entry now history w.nodup n.name
  rw [node?_of_mem w.nodup mem, Option.bind_some] at look
  have bound : List.lookup n.name (frameOf σ st memo entry now history).bound = none := rfl
  have constant : σ.constant n.name = none := Option.isNone_iff_eq_none.mp (w.noConst n mem)
  cases found : frameEntry σ memo n with
  | none =>
    rw [found] at look
    have read : readAt σ.toRelSetting (frameOf σ st memo entry now history) false (.name n.name) = none := by
      simp only [readAt, bound, look, constRead, constant]
    rw [read]
    rfl
  | some e =>
    rw [found] at look
    have read : readAt σ.toRelSetting (frameOf σ st memo entry now history) false (.name n.name) =
        some (.held e.root e.held, e.ty, false) := by
      simp only [readAt, bound, look]
    rw [read, entry_type found]
    change ((Cursor.value? (.held e.root e.held)).bind (σ.measure n.ty m)).map Val.int = none
    cases Cursor.value? (.held e.root e.held) with
    | none => rfl
    | some c =>
      rw [Option.bind_some, unread c]
      rfl

/-- No fact without a condition measures such a node in a covered state. -/
theorem unmeasured {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation} (wf : st.WellFormed = true)
    (cover : CoversUnder σ st a v) {f : Fact} (mem : f ∈ st.facts) (plain : f.plain = true) {r : Rel}
    (stated : f.stated = .rel r) {p : String × String} (read : p ∈ r.valueMeasures) {n : SNode σ}
    (node : n ∈ st.nodes) (name : n.name = p.1) (unread : ∀ c, σ.measure n.ty p.2 c = none) : False := by
  obtain ⟨z, value⟩ := ObligationProblem.measure_of_defined
    (ObligationProblem.rel_valued r true (plain_true cover mem plain stated) _ (valueMeasures_mem read))
  rw [← name, measure_none wf node unread] at value
  cases value

variable {src : Source}

/-- The types a row takes and gives have no measure. -/
theorem row_unmeasured {T : Ty} (row : L3.RowTy T) (m : String) (c : Owned) :
    (siteStateSetting src).measure (MT.owned T) m c = none := by
  have cells : measuresOf (siteInput src).inv T = [] := by
    cases row with
    | primitive prim =>
      cases T with
      | int b s =>
        unfold measuresOf rowOf
        split <;> first | contradiction | rfl
      | float w =>
        unfold measuresOf rowOf
        split <;> first | contradiction | rfl
      | unit => rfl
      | _ => cases prim
    | bool =>
      have parts : (rowOf (siteInput src).inv (.named (.prelude "Bool") [] [] [])).parts = .payloadFieldsOwned :=
        rowOf_enum namedRow_bool (site_prelude src prelude_bool) rfl
      refine fields_no_measure (t := .named (.prelude "Bool") [] [] []) ?_
      rw [parts]
      rfl
    | @checked t e _ _ =>
      have parts : (rowOf (siteInput src).inv (.named (.prelude "Result") [t, e] [] [])).parts =
          .payloadFieldsOwned :=
        rowOf_enum Values.namedRow_result (site_prelude src Values.prelude_result) rfl
      refine fields_no_measure (t := .named (.prelude "Result") [t, e] [] []) ?_
      rw [parts]
      rfl
  have cell : (siteInput src).measureCell (MT.owned T) m = none := by
    change (measuresOf (siteInput src).inv T).find? _ = none
    rw [cells]
    rfl
  change (((siteInput src).measureCell (MT.owned T) m).bind _).map Int.ofNat = none
  rw [cell]
  rfl

theorem numeric_row {T : Ty} (h : Numeric T) : L3.RowTy T := by
  obtain ⟨n, hn⟩ := h
  have eq := Values.NumTy.ofTy?_ty hn
  subst eq
  cases n <;> exact .primitive rfl

/-! ## What an application reads -/

private theorem operand_reads : ∀ (xs : List Term) {s : Term},
    s ∈ Terms.formedReads (Terms.normAt (xs.foldr Terms.cons .nil)) → ∃ x ∈ xs, s ∈ x.reads
  | [], s, h => by
    have h : s ∈ ([] : List Term) := h
    cases h
  | x :: xs, s, h => by
    have h : s ∈ x.reads ++ Terms.formedReads (Terms.normAt (xs.foldr Terms.cons .nil)) := h
    rcases List.mem_append.mp h with first | rest
    · exact ⟨x, List.mem_cons_self, first⟩
    · obtain ⟨y, mem, read⟩ := operand_reads xs rest
      exact ⟨y, List.mem_cons_of_mem _ mem, read⟩

/-- A term reads what the operand reads, or what an earlier fact reads that
has a condition only where the term has one. -/
def ReadsFrom {σ : StateSetting} (st : State σ) (c : Cond) (x s : Term) : Prop :=
  s ∈ x.reads ∨ ∃ f ∈ st.facts, (c = [] → f.plain = true) ∧ ∃ r, f.stated = .rel r ∧ s ∈ r.reads

private theorem through_reads {σ : StateSetting} {st : State σ} {x : Term} {ops : List String} {c : Cond}
    {t s : Term} (mem : (c, t) ∈ Kernel.rowOperands st x ops) (read : s ∈ t.reads) : ReadsFrom st c x s := by
  unfold Kernel.rowOperands at mem
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
    exact .inl read
  obtain ⟨f, hf, eq⟩ := List.mem_filterMap.1 mem
  split at eq
  · rename_i a op ts xs _ stated
    split at eq
    · rename_i chosen
      cases eq
      simp only [Bool.and_eq_true] at chosen
      refine .inr ⟨f, hf, fun none_ => ?_, _, stated, List.mem_append_right _ read⟩
      unfold Fact.plain
      rw [none_, chosen.1.1]
      rfl
    · cases eq
  · cases eq

private theorem parts_empty {c d : Cond} (h : (c ++ d).eraseDups = []) : c = [] ∧ d = [] := by
  have none_ : ∀ x, x ∉ c ++ d := by
    intro x mem
    have inside := List.mem_eraseDups.mpr mem
    rw [h] at inside
    cases inside
  exact List.append_eq_nil_iff.mp (List.eq_nil_iff_forall_not_mem.mpr none_)

private theorem ReadsFrom.weaken {σ : StateSetting} {st : State σ} {c d : Cond} {x s : Term}
    (h : ReadsFrom st c x s) (into : d = [] → c = []) : ReadsFrom st d x s := by
  rcases h with here | ⟨f, mem, plain, more⟩
  · exact .inl here
  · exact .inr ⟨f, mem, fun eq => plain (into eq), more⟩

theorem application_reads {σ : StateSetting} {st : State σ} {r : String} {xs : List Term} {c : Cond}
    {app s : Term} (mem : (c, app) ∈ resultApplications st r xs) (read : s ∈ app.reads) :
    ∃ x ∈ xs, ReadsFrom st c x s := by
  unfold resultApplications at mem
  split at mem
  · cases List.mem_singleton.1 mem
    obtain ⟨x, hx, here⟩ := operand_reads _ read
    exact ⟨x, hx, .inl here⟩
  · rename_i x y _
    obtain ⟨⟨d, u⟩, hu, eq⟩ := List.mem_map.1 mem
    cases eq
    obtain ⟨z, hz, here⟩ := operand_reads [x, u] read
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨z, List.mem_cons_self, .inl here⟩
    · obtain rfl := List.mem_singleton.1 hz
      exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, through_reads hu here⟩
  · rename_i x y _
    obtain ⟨⟨d, u⟩, hu, inner⟩ := List.mem_flatMap.1 mem
    obtain ⟨⟨e, w⟩, hw, eq⟩ := List.mem_filterMap.1 inner
    dsimp only at eq
    split at eq
    · cases eq
    · cases eq
      obtain ⟨z, hz, here⟩ := operand_reads [u, w] read
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, (through_reads hu here).weaken fun eq => (parts_empty eq).1⟩
      · obtain rfl := List.mem_singleton.1 hz
        exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self,
          (through_reads hw here).weaken fun eq => (parts_empty eq).2⟩
  · cases mem

private theorem term_measures {σ : StateSetting} {st : State σ} {x y m : String}
    (h : Term.measure (.name y) m ∈ (st.termOf x).reads) : False := by
  unfold State.termOf at h
  split at h
  · have h : Term.measure (.name y) m ∈ ([] : List Term) := h
    cases h
  · have h : Term.measure (.name y) m ∈ [Term.name (st.canon x)] := h
    cases List.mem_singleton.1 h

private theorem listed_measure {r : Rel} {y m : String} (h : Term.measure (.name y) m ∈ r.reads) :
    (y, m) ∈ r.valueMeasures := List.mem_filterMap.2 ⟨_, h, rfl⟩

/-! ## The evidence after a step -/

/-- A name of a node whose type a row takes or gives. -/
def OfRow (st : SiteState src) (y : String) : Prop :=
  ∃ n ∈ st.nodes, n.name = y ∧ ∃ T, n.ty = MT.owned T ∧ L3.RowTy T

private theorem operands_ofRow {st : SiteState src} {r : String} {args : List String} {occ : Occurrence}
    (wf : st.WellFormed = true) (reads : args.all st.readsVal = true)
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (numeric : ∀ t ∈ occ.tys, Numeric t) : ∀ t ∈ args.map st.termOf, Over (OfRow st) t := by
  intro t mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  have types := (readOccurrence_spec read).2.2.1
  obtain ⟨n, node, called, _⟩ := isVal_mem (st := st) (x := st.canon x) (List.all_eq_true.1 reads x hx)
  have own : OfRow st (st.canon x) := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have inside : i < occ.tys.length := by
      rw [DomainAtom.mapM_length types]
      exact (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨y, hy, type⟩ := mapM_get types (List.getElem?_eq_getElem inside)
    rw [hi] at hy
    cases hy
    rw [← called, tyOf_of_mem (wf_parts wf).1 node] at type
    exact ⟨n, node, called, _, ownedTy_some type, numeric_row (numeric _ (List.getElem_mem inside))⟩
  unfold State.termOf
  split
  · exact over_literal _ _ _
  · exact over_name own

/-- The facts a step records ask for no measure beyond those its ordinary
act left. -/
theorem siteAct_measures (laws : StateLaws (siteStateSetting src)) {st : SiteState src}
    {act : Act (siteStateSetting src)} {b : ArrivalAt (siteStateSetting src)} {v w : SValuation}
    (wf : st.WellFormed = true) (formed : (taken st act).formedIn st = true) (kept : KeepsInputs st v w)
    (raw : CoversUnder _ (st.perform (taken st act)) b w)
    (true_ : ∀ f, Records st act f → FactTrue (st.perform (taken st act)) b w f) (run : Runs st act v w)
    (typed : MeasuresTyped _ (st.perform (taken st act)) w) : MeasuresTyped _ (siteAct st act) w := by
  obtain ⟨sub, wf'⟩ := Identities.perform_ok laws wf formed
  have after := siteAct_wf wf' (records_formed laws wf formed)
  have cover := siteAct_covered raw true_
  have same := siteAct_nodes st act
  have content := content_sub w wf' after fun n hn => by rw [same]; exact hn
  rintro p ⟨f, hf, plain, r, stated, read⟩ n hn name c hc
  rw [same] at hn
  rw [content n hn] at hc
  suffices PlainlyRead (st.perform (taken st act)) p from typed p this n hn name c hc
  rcases (siteAct_adds st act).new f hf with old | ⟨_, record⟩
  · exact ⟨f, old, plain, r, stated, read⟩
  cases record with
  | @row label key args ty occ row rt _ occurrence selected quiet open_ _ made =>
    have ordinary : taken st (.row label key args ty) = .row label key args ty := by
      simp only [taken, occurrence, selected, quiet, open_, Bool.and_false, Bool.false_eq_true, ite_false]
    obtain ⟨_, ws, z, performed⟩ := run label key args ty occ row rt rfl occurrence selected quiet open_
    obtain rfl := performed.result
    rw [ordinary] at formed raw typed sub wf' hn same ⊢
    have left := performed_left laws b wf formed kept occurrence selected quiet performed
    cases made with
    | @result i s route here =>
      exfalso
      have parts : (st.fresh label && args.all st.readsVal && st.operandTypes key (args.map st.canon)) = true := formed
      simp only [Bool.and_eq_true] at parts
      have loud : occ.op.isChecked = true ∨ rt ≠ Ty.bool := by
        cases checked : occ.op.isChecked with
        | true => exact .inl rfl
        | false =>
          refine .inr fun eq => ?_
          rw [eq] at quiet
          have quiet : (!occ.op.isChecked && true) = false := quiet
          rw [checked] at quiet
          cases quiet
      obtain ⟨numeric, result⟩ := loud_types selected loud
      obtain ⟨m, ys, found⟩ := DescribeProof.applyRow_found laws wf parts.1.1 key args (MT.owned rt)
      have into : ∀ y, OfRow st y → OfRow (st.perform (.row label key args (MT.owned rt))) y :=
        fun y ⟨k, mem, rest⟩ => ⟨k, sub k mem, rest⟩
      have good := (clauses_over (P := OfRow (st.perform (.row label key args (MT.owned rt)))) occurrence selected
        ⟨m, found.mem, found.called, rt, found.type, result⟩
        (fun t mem => (operands_ofRow wf parts.1.2 occurrence numeric t mem).mono into) here).2
      have stated : s = .rel r := stated
      subst stated
      obtain ⟨k, mem, called, T, type, rows⟩ := good.names p.1 (mem_rel_names.2 ⟨_, valueMeasures_mem read, rfl⟩)
      refine unmeasured after cover hf plain rfl read (n := k) (by rw [same]; exact mem) called fun c => ?_
      rw [type]
      exact row_unmeasured rows _ c
    | @application i d app here =>
      cases stated
      have none_ : d = [] := by
        unfold Fact.plain at plain
        exact List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 plain).1
      have inside : Term.measure (.name p.1) p.2 ∈ (Term.name _).reads ++ app.reads := valueMeasures_mem read
      rcases List.mem_append.1 inside with bad | inside
      · have bad : Term.measure (.name p.1) p.2 ∈ [Term.name _] := bad
        cases List.mem_singleton.1 bad
      obtain ⟨x, hx, from_⟩ := application_reads here inside
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      rcases from_ with bad | ⟨g, hg, plainly, q, eq, reads⟩
      · exact (term_measures bad).elim
      · exact ⟨g, left.facts g hg, plainly none_, q, eq, listed_measure reads⟩

theorem taken_shape {st : SiteState src} {act : Act (siteStateSetting src)} (shape : EdgeShape act) :
    EdgeShape (taken st act) := by
  cases act with
  | row name r args ty =>
    unfold taken
    dsimp only
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  | _ => exact shape

/-- One step carries the evidence of its input state to the state it leaves.
The caller gives the ordinary act, the operands' values and the result, and
what its run then knows (`next`). -/
theorem site_step (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    {st : SiteState src} {act : Act (siteStateSetting src)} {a b : ArrivalAt (siteStateSetting src)}
    {prior next : SValuation → Prop} {v : SValuation} (h : StateProof.Measured st a prior v) (typed : RowsTyped st v)
    (shape : EdgeShape act) (formed : (taken st act).formedIn st = true)
    (free : st.has "%quotient bound" = false)
    (one : ActsTaken _ st [taken st act] a b prior next) (from_ : ∀ w, next w → FromAct st (taken st act) a b prior w)
    (runs : ∀ v w, CoversUnder _ st a v → KeepsInputs st v w → next w →
      CoversUnder _ (st.perform (taken st act)) b w → Runs st act v w) :
    ∃ w, StateProof.Measured (siteAct st act) b next w ∧
      RowsTyped (siteAct st act) w ∧ KeepsInputs st v w ∧
      ∀ {row alive id}, ReferentVersions.AtFormals st v
          (ReferentVersions.ValueAt (siteStateSetting src) row alive a.store) →
        ReferentVersions.ActsSupport row id st [taken st act] a prior →
        ReferentVersions.AtFormals (siteAct st act) w
          (ReferentVersions.ValueAt (siteStateSetting src) row alive b.store) := by
  have wf := h.wf.wellFormed
  have ok : st.actsFormed [taken st act] = true := by simp [State.actsFormed, formed]
  obtain ⟨w, m, inputs, values⟩ := h.afterActs laws cells one ok
    fun x mem => by rw [List.mem_singleton.1 mem]; exact taken_shape shape
  have m : StateProof.Measured (st.perform (taken st act)) b next w := m
  have keeps := inputs.keeps laws wf ok
  have given := runs v w h.covered keeps m.input m.covered
  have typed := typed.took (FromAct.took (from_ w m.input) h.covered m.covered)
  have records := records_true laws wf formed free typed h.covered h.stores keeps m.covered given
  have after := siteAct_wf m.wf.wellFormed (records_formed laws wf formed)
  have nodes : ∀ n ∈ (st.perform (taken st act)).nodes, n ∈ (siteAct st act).nodes := fun n hn => by
    rw [siteAct_nodes]
    exact hn
  obtain ⟨fs, shape_⟩ := (siteAct_adds st act).shape
  have cover := siteAct_covered m.covered records
  have measures := siteAct_measures laws wf formed keeps m.covered records given m.typed
  refine ⟨w, m.advance (wellFormed_iff.mp after) nodes (by rw [shape_]) (fun _ _ => rfl) rfl (fun _ _ _ _ => rfl)
    m.input cover measures, siteAct_typed laws wf formed typed keeps m.covered given, keeps, fun start support => ?_⟩
  have reached : ReferentVersions.AtFormals (st.perform (taken st act)) w _ := values start support
  exact reached.kept m.wf.wellFormed after nodes (by rw [shape_]) (by rw [shape_]) fun _ _ => rfl

/-! ## A run of steps -/

/-- The writes each step of a run makes keep the parameters' versions apart. -/
def StepsSupport (row : List RowEntry) (id : ActId) (st : SiteState src) (acts : List (Act (siteStateSetting src)))
    (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop) : Prop :=
  ∀ pre act post, acts = pre ++ act :: post → ∀ d mid, Performs st pre a d prior mid →
    ReferentVersions.ActsSupport row id (siteActs st pre) [taken (siteActs st pre) act] d mid

/-- A run of steps carries the evidence. None of its premises speaks of a
recorded fact, or of a valuation other than one that reaches its step. -/
theorem performs_measured (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    {st : SiteState src} {acts : List (Act (siteStateSetting src))} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} (run : Performs st acts a b prior out) {v : SValuation}
    (shape : ∀ act ∈ acts, EdgeShape act) (h : StateProof.Measured st a prior v) (typed : RowsTyped st v) :
    ∃ w, StateProof.Measured (siteActs st acts) b out w ∧ RowsTyped (siteActs st acts) w ∧ KeepsInputs st v w ∧
      ∀ {row alive id}, ReferentVersions.AtFormals st v
          (ReferentVersions.ValueAt (siteStateSetting src) row alive a.store) →
        StepsSupport row id st acts a prior →
        ReferentVersions.AtFormals (siteActs st acts) w
          (ReferentVersions.ValueAt (siteStateSetting src) row alive b.store) := by
  induction run generalizing v with
  | nil s a prior => exact ⟨v, h, typed, fun _ _ => rfl, fun start _ => start⟩
  | cons s act acts a b c prior out formed free one runs rest ih =>
    obtain ⟨u, m, types, keeps, values⟩ := site_step laws cells h typed (shape act List.mem_cons_self) formed free
      (.cons _ _ _ _ _ _ _ _ one (.nil _ _ _)) (fun _ h => h) runs
    obtain ⟨w, done, last, kept, more⟩ := ih (fun x mem => shape x (List.mem_cons_of_mem _ mem)) m types
    refine ⟨w, done, last, ?_, ?_⟩
    · have inside : ∀ n ∈ s.nodes, n ∈ (siteAct s act).nodes := by
        rw [siteAct_nodes]
        exact (Identities.perform_ok laws h.wf.wellFormed formed).1
      exact fun n hn => (keeps n hn).trans (Identities.keeps_down h.wf.wellFormed m.wf.wellFormed inside kept n hn)
    intro row alive id start support
    refine more (id := id) (values (id := id) start ?_) ?_
    · exact support [] act acts rfl a prior (.nil s a prior)
    · intro pre next post eq d mid earlier
      exact support (act :: pre) next post (congrArg (List.cons act) eq) d mid
        (.cons s act pre a b d prior mid formed free one runs earlier)
  | known s act acts a b c prior x value out formed free val one runs rest ih =>
    obtain ⟨u, m, types, keeps, values⟩ := site_step laws cells h typed (shape act List.mem_cons_self) formed free
      (.known _ _ _ _ _ _ _ x value _ val one (.nil _ _ _)) (fun _ h => h.1) runs
    obtain ⟨w, done, last, kept, more⟩ := ih (fun x mem => shape x (List.mem_cons_of_mem _ mem)) m types
    refine ⟨w, done, last, ?_, ?_⟩
    · have inside : ∀ n ∈ s.nodes, n ∈ (siteAct s act).nodes := by
        rw [siteAct_nodes]
        exact (Identities.perform_ok laws h.wf.wellFormed formed).1
      exact fun n hn => (keeps n hn).trans (Identities.keeps_down h.wf.wellFormed m.wf.wellFormed inside kept n hn)
    intro row alive id start support
    refine more (id := id) (values (id := id) start ?_) ?_
    · exact support [] act acts rfl a prior (.nil s a prior)
    · intro pre next post eq d mid earlier
      exact support (act :: pre) next post (congrArg (List.cons act) eq) d mid
        (.known s act pre a b d prior x value mid formed free val one runs earlier)

open DescribeProof.FormalsApart

private theorem step_separate (laws : StateLaws (siteStateSetting src))
    {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)} {act : Act (siteStateSetting src)}
    {v : SValuation} (wf : s.WellFormed = true) (formed : (taken s act).formedIn s = true)
    (step : ActTaken _ s v a b (taken s act)) (sep : Separate s a) :
    Separate (siteAct s act) b := by
  obtain ⟨fs, eq⟩ := (siteAct_adds s act).shape
  rw [eq]
  exact (act_apart laws wf formed step sep).within ⟨rfl, fun _ root => .inl root⟩ rfl

/-- The facts recorded beside an operation change no placement. The measured
arrival supplies an actual valuation for the next step, including after a
step that fixes the content of a newly created handle. -/
theorem performs_separate (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    {s : SiteState src} {acts : List (Act (siteStateSetting src))} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} {v : SValuation} (run : Performs s acts a b prior out)
    (shape : ∀ act ∈ acts, EdgeShape act) (h : Measured s a prior v) (typed : RowsTyped s v)
    (sep : Separate s a) : Separate (siteActs s acts) b := by
  induction run generalizing v with
  | nil => exact sep
  | cons s act acts a b c prior out formed free one runs rest ih =>
    obtain ⟨_, m, types, _⟩ := site_step laws cells h typed (shape act List.mem_cons_self) formed free
      (.cons _ _ _ _ _ _ _ _ one (.nil _ _ _)) (fun _ h => h) runs
    obtain ⟨_, _, step⟩ := one v h.input h.covered
    exact ih (fun x mem => shape x (List.mem_cons_of_mem _ mem)) m types
      (step_separate laws h.wf.wellFormed formed step sep)
  | known s act acts a b c prior x value out formed free val one runs rest ih =>
    obtain ⟨_, m, types, _⟩ := site_step laws cells h typed (shape act List.mem_cons_self) formed free
      (.known _ _ _ _ _ _ _ x value _ val one (.nil _ _ _)) (fun _ h => h.1) runs
    obtain ⟨_, _, step, _⟩ := one v h.input h.covered
    exact ih (fun x mem => shape x (List.mem_cons_of_mem _ mem)) m types
      (step_separate laws h.wf.wellFormed formed step sep)

private theorem taken_writes (s : SiteState src) (act : Act (siteStateSetting src)) :
    (taken s act).writes = act.writes := by
  cases act with
  | row =>
    unfold taken
    dsimp only
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  | _ => rfl

variable {α : Type} {body : Body α} {saved : Store} {id : ActId}
  {s : SiteState src} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
  {acts : List (Act (siteStateSetting src))}

/-- Only a write or a write through a reference needs the source of an edit.
The row and its entry store stay the same at all cuts. -/
theorem support_of_edits (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    (h : Measured s a prior v) (typed : RowsTyped s v) (sep : Separate s a)
    (apart : ParameterWritesApart saved body id) (shape : ∀ act ∈ acts, EdgeShape act)
    (edits : ∀ pre act post, acts = pre ++ act :: post → act.writes = true →
      ∀ d mid, Performs s pre a d prior mid →
        ReferentVersions.EditsAt (siteActs s pre) [taken (siteActs s pre) act] d mid saved body id) :
    StepsSupport body.row id s acts a prior := by
  intro pre act post eq d mid run
  have first : ∀ x ∈ pre, EdgeShape x := fun x mem => shape x (by rw [eq]; exact List.mem_append_left _ mem)
  refine ⟨performs_separate laws cells run first h typed sep, α, body, saved, rfl, apart, ?_⟩
  intro before x after split_ writes
  have mem : x ∈ [taken (siteActs s pre) act] := by rw [split_]; simp
  rw [List.mem_singleton.mp mem, taken_writes] at writes
  exact edits pre act post eq writes d mid run before x after split_ (by
    rw [List.mem_singleton.mp mem, taken_writes]; exact writes)

theorem support_of_no_writes (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    (h : Measured s a prior v) (typed : RowsTyped s v) (sep : Separate s a)
    (apart : ParameterWritesApart saved body id) (shape : ∀ act ∈ acts, EdgeShape act)
    (quiet : ∀ act ∈ acts, act.writes = false) : StepsSupport body.row id s acts a prior := by
  apply support_of_edits laws cells h typed sep apart shape
  intro pre act post eq writes
  rw [quiet act (by rw [eq]; simp)] at writes
  cases writes

#print axioms support_of_edits
#print axioms support_of_no_writes
#print axioms site_step
#print axioms performs_measured

end Kernel.SiteSteps
