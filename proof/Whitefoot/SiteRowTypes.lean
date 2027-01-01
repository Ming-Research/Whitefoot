module

public import Whitefoot.SiteApplications
public import Whitefoot.RowTransfers
public import Whitefoot.TableEquations

/-! # A step keeps the types of the row facts [OP-17, STATE-1]

The condition `RowsTyped` stays with a state along the acts of a site. A
new equation with a quotient or a power comes from an application the site
names, or from a right shift. Both have the type of the result. With it a
run of steps asks its caller for the operands' values and the results
alone. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend QuotientProof OperationFacts L3

variable {src : Source}

/-! ## The types of the new facts -/

private theorem type_two {T : String → Option (siteRelSetting src).Ty} {x y : Term} {A B : Ty}
    (types : typesOf (siteRelSetting src) T (.cons x (.cons y .nil)) = some [MT.owned A, MT.owned B]) :
    typeOf (siteRelSetting src) T x = some (MT.owned A) ∧ typeOf (siteRelSetting src) T y = some (MT.owned B) := by
  simp only [typesOf] at types
  cases first : typeOf (siteRelSetting src) T x with
  | none =>
    rw [first] at types
    cases types
  | some a =>
    cases second : typeOf (siteRelSetting src) T y with
    | none =>
      rw [first, second] at types
      cases types
    | some b =>
      rw [first, second] at types
      cases types
      exact ⟨rfl, rfl⟩

private theorem row_two {T : String → Option (siteRelSetting src).Ty} {op : String} {o : Op} {row : ScalarRow}
    {x y : Term} {A B rt : Ty} (spelled : OpFamily.ofSpelling? op = some (.op o))
    (selected : o.select? (siteInput src).inv [] [] [A, B] = some (row, rt))
    (first : typeOf (siteRelSetting src) T x = some (MT.owned A))
    (second : typeOf (siteRelSetting src) T y = some (MT.owned B)) :
    typeOf (siteRelSetting src) T (.row op [] (.cons x (.cons y .nil))) = some (MT.owned rt) := by
  simp only [typeOf, typesOf, first, second]
  change (opRowType (siteInput src).inv [] op [] [A, B]).map MT.owned = _
  unfold opRowType
  rw [spelled]
  dsimp only
  rw [selected]
  rfl

private theorem shift_types {targs tys : List Ty} {op : Op} {rt : Ty} {c : FactCtx} {t : IntTy}
    (admitted : admitsShift id (Inventory.of []) [] op targs tys = some rt) (same : c.tys = tys)
    (type : c.intTy? = some t) : tys = [t.ty, IntTy.u32.ty] ∧ rt = t.ty := by
  unfold admitsShift at admitted
  split at admitted
  · rename_i T U
    split at admitted
    · rename_i given
      cases admitted
      simp only [Bool.and_eq_true] at given
      have second : U = Ty.u32 := (Ty.beq_iff _ _).mp given.2
      have first : T = t.ty := by
        unfold FactCtx.intTy? at type
        rw [same] at type
        dsimp only at type
        split at type
        · rename_i i found
          cases type
          exact (Values.NumTy.ofTy?_ty found).symm
        · cases type
      rw [first, second]
      exact ⟨rfl, rfl⟩
    · cases admitted
  · cases admitted

/-- A list of terms that has types has as many. -/
private theorem types_length {σ : RelSetting} {T : String → Option σ.Ty} : ∀ {terms : List Term} {tys : List σ.Ty},
    typesOf σ T (terms.foldr Terms.cons .nil) = some tys → terms.length = tys.length
  | [], tys, h => by
    simp only [List.foldr_nil, typesOf] at h
    cases h
    rfl
  | t :: rest, tys, h => by
    simp only [List.foldr_cons, typesOf] at h
    cases first : typeOf σ T t with
    | none =>
      rw [first] at h
      cases h
    | some ty =>
      cases more : typesOf σ T (rest.foldr Terms.cons .nil) with
      | none =>
        rw [first, more] at h
        cases h
      | some others =>
        rw [first, more] at h
        cases h
        exact congrArg (· + 1) (types_length more)

/-- The result facts of an operation have one type on both sides. -/
private theorem result_typed {st next : SiteState src} {name : String} {args : List String} {occ : Occurrence}
    {row : ScalarRow} {rt : Ty} {s : Stated} {i : Nat}
    (context : occ.ctx.tys = occ.tys)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt))
    (operands : typesOf (siteRelSetting src) (typing next) ((args.map st.termOf).foldr Terms.cons .nil) =
      some (occ.tys.map MT.owned))
    (result : typeOf (siteRelSetting src) (typing next) (.name (next.canon name)) = some (MT.owned rt))
    (mem : (s, none) ∈ rowClauses st args occ row (next.canon name)) :
    RowTyped next ⟨s!"{name}:result{i}", [], s, .row, none⟩ := by
  intro a op ts xs _ _ stated _
  have stated : s = .rel (.cmp .eq a (.row op ts xs)) := stated
  obtain ⟨fact, given, clause⟩ := List.mem_flatMap.mp mem
  have plain : ∀ t ∈ args.map st.termOf, t.isRow = false := by
    intro t mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    unfold State.termOf
    split <;> rfl
  obtain ⟨inside, _, admitted⟩ := Op.select?_some selected
  rcases TableEquations.step_calm inside _ _ fact given with calm | ⟨rfl, t, type, rfl⟩
  · exact False.elim (TableEquations.calm_clause plain fact calm [] clause a op ts xs stated)
  · obtain ⟨tys, rfl⟩ := shift_types (op := occ.op) admitted context type
    rw [tys] at operands
    generalize args.map st.termOf = terms at operands clause
    have two : terms.length = 2 := types_length operands
    rcases terms with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · exact absurd two (by simp)
    · exact absurd two (by simp)
    · obtain ⟨first, second⟩ := type_two operands
      have shape := stated.symm.trans (TableEquations.quotient_clause clause)
      cases shape
      refine ⟨MT.owned t.ty, result, ?_⟩
      exact row_two FactsExact.spell_div (FactsExact.select_div _ t) first
        (row_two FactsExact.spell_ishl (FactsExact.select_ishl _ t) rfl second)
    · exact absurd two (by simp)

/-! ## One step -/

/-- What the caller gives of an operation whose facts are recorded: the
values of its operands before the act, and of its result after it. -/
def Runs (st : SiteState src) (act : Act (siteStateSetting src)) (v w : SValuation) : Prop :=
  ∀ name r args ty occ row rt, act = .row name r args ty →
    readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ →
    occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) →
    silent occ.op rt = false → undecided st r args occ = false →
    name ≠ "%quotient bound" ∧ ∃ ws z, Performed st name r args ty occ row rt v w ws z

/-- No act takes an edge of a join. -/
theorem act_keepsTook {σ : StateSetting} {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {act : Act σ}
    (h : ActTaken σ st v a a' act) : a'.took = a.took := by
  have same : a' = a → a'.took = a.took := fun eq => by rw [eq]
  cases act with
  | write =>
    obtain ⟨_, _, _, _, _, _, hs, _⟩ := h
    exact hs.2.2.1
  | through =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩ := h
    exact hs.2.2.1
  | declare =>
    obtain ⟨_, _, _, _, took, _⟩ := h
    exact took
  | atomic =>
    obtain ⟨_, _, _, _, took, _⟩ := h
    exact took
  | branch => exact same h.2.2
  | leave =>
    obtain ⟨left, _⟩ := h
    rw [left]
  | _ => exact same h.1

/-- So a step meets the same conditions on both sides. -/
theorem FromAct.took {σ : StateSetting} {st next : State σ} {act : Act σ} {a b : ArrivalAt σ}
    {prior : SValuation → Prop} {v w : SValuation} (from_ : FromAct st act a b prior w)
    (cover : CoversUnder _ st a v) (raw : CoversUnder _ next b w) : w.took = v.took := by
  obtain ⟨_, _, _, _, _, one, _⟩ := from_
  exact raw.1.trans ((act_keepsTook one).trans cover.1.symm)

private theorem ordinary_typed {st : SiteState src} {act : Act (siteStateSetting src)} {w : SValuation}
    (typed : RowsTyped st w)
    (wf' : (st.perform act).WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ (st.perform act).nodes) :
    RowsTyped (st.perform act) w := by
  intro f mem holds a op ts xs source route stated known
  have old : f ∈ st.facts := by
    by_cases row : ∃ name r args ty, act = .row name r args ty
    · obtain ⟨name, r, args, ty, rfl⟩ := row
      exact applied_row st name r args ty source stated mem
    · exact RowsFrom.perform st act (fun name r args ty eq => row ⟨name, r, args, ty, eq⟩) f mem source
  exact (typed f old holds).step wf' sub a op ts xs source route stated known

theorem siteAct_typed (laws : StateLaws (siteStateSetting src)) {st : SiteState src}
    {act : Act (siteStateSetting src)} {b : ArrivalAt (siteStateSetting src)} {v w : SValuation}
    (wf : st.WellFormed = true) (formed : (taken st act).formedIn st = true) (typed : RowsTyped st w)
    (kept : KeepsInputs st v w) (raw : CoversUnder _ (st.perform (taken st act)) b w) (run : Runs st act v w) :
    RowsTyped (siteAct st act) w := by
  obtain ⟨sub, wf'⟩ := Identities.perform_ok laws wf formed
  have after := siteAct_wf wf' (records_formed laws wf formed)
  have same := siteAct_nodes st act
  have ordinary := ordinary_typed typed wf' sub
  intro f mem holds
  suffices RowTyped (st.perform (taken st act)) f from
    this.step after fun n hn => by rw [same]; exact hn
  rcases (siteAct_adds st act).new f mem with old | ⟨_, record⟩
  · exact ordinary f old holds
  cases record with
  | @row name r args ty occ row rt _ read selected quiet open_ _ made =>
    have plain : taken st (.row name r args ty) = .row name r args ty := by
      simp only [taken, read, selected, quiet, open_, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [plain] at formed raw ⊢
    obtain ⟨_, ws, z, performed⟩ := run name r args ty occ row rt rfl read selected quiet open_
    obtain rfl := performed.result
    have left := performed_left laws b wf formed kept read selected quiet performed
    have rise := frame_typing left.wf (evalAll _ w (st.perform (.row name r args (MT.owned rt))))
      b.entry b.store b.history
    have result := typeOf_mono (σ := siteRelSetting src) rise _ _ left.result.type
    obtain ⟨spelled, names, _, _, context, _⟩ := readOccurrence_spec read
    cases made with
    | @result i s route here =>
      intro a op ts xs source none_ stated known
      have none_ : route = none := none_
      subst none_
      exact result_typed context selected (typesOf_mono (σ := siteRelSetting src) rise _ _ left.operands.types)
        result here a op ts xs source rfl stated known
    | @application i c app here =>
      obtain ⟨_, here⟩ := application_read left.wf typed left.nodes left.facts raw.2.2.2.2 spelled names
        selected performed.value left.operands here
      have type := (here holds).1
      intro a op ts xs _ _ stated _
      have stated : Stated.rel (.cmp .eq (.name _) app) = .rel (.cmp .eq a (.row op ts xs)) := stated
      cases stated
      exact ⟨_, result, type⟩

/-! ## A run of steps -/

/-- The acts of a site from a state, with what their caller knows of each
operation. The recorded facts are no premise. A run may know the content of a
value its act makes (`known`), as one that makes an object knows its handle
(`ActsTaken.known`). -/
inductive Performs : SiteState src → List (Act (siteStateSetting src)) →
    ArrivalAt (siteStateSetting src) → ArrivalAt (siteStateSetting src) →
    (SValuation → Prop) → (SValuation → Prop) → Prop
  | nil (s a) (prior : SValuation → Prop) : Performs s [] a a prior prior
  | cons (s act acts a b c) (prior out : SValuation → Prop) :
      (taken s act).formedIn s = true →
      s.has "%quotient bound" = false →
      (∀ v, prior v → CoversUnder _ s a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ s.nodes, batch.lookup n.name = none) ∧ ActTaken _ s (v.supply batch) a b (taken s act)) →
      (∀ v w, CoversUnder _ s a v → KeepsInputs s v w → FromAct s (taken s act) a b prior w →
        CoversUnder _ (s.perform (taken s act)) b w → Runs s act v w) →
      Performs (siteAct s act) acts b c (FromAct s (taken s act) a b prior) out →
      Performs s (act :: acts) a c prior out
  | known (s act acts a b c) (prior : SValuation → Prop) (x : String) (h : Held) (out : SValuation → Prop) :
      (taken s act).formedIn s = true →
      s.has "%quotient bound" = false →
      (s.perform (taken s act)).isVal x = true →
      (∀ v, prior v → CoversUnder _ s a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ s.nodes, batch.lookup n.name = none) ∧ ActTaken _ s (v.supply batch) a b (taken s act) ∧
          contentIn (evalAll _ (v.supply batch) (s.perform (taken s act))) x = some h) →
      (∀ v w, CoversUnder _ s a v → KeepsInputs s v w → FromKnown s (taken s act) a b prior x h w →
        CoversUnder _ (s.perform (taken s act)) b w → Runs s act v w) →
      Performs (siteAct s act) acts b c (FromKnown s (taken s act) a b prior x h) out →
      Performs s (act :: acts) a c prior out

/-- What the check of an edge gives of its acts: each is formed in the state
the site takes it in, and no operation lacks its domain there. No member's
judgment reads the edges before a launch, so a run takes this of them. -/
structure EdgeFormed (st : SiteState src) (acts : List (Act (siteStateSetting src))) : Prop where
  formed : ∀ before act after, acts = before ++ act :: after → act.formedIn (siteActs st before) = true
  kept : ∀ before name r args ty after, acts = before ++ .row name r args ty :: after →
    siteRowFaults (siteStateParams src) rowDerives (siteActs st before) r args = []

/-- The first act of such an edge is taken as it is written. -/
theorem EdgeFormed.ordinary {st : SiteState src} {act : Act (siteStateSetting src)}
    {acts : List (Act (siteStateSetting src))} (h : EdgeFormed st (act :: acts)) : taken st act = act := by
  cases act with
  | row name r args ty =>
    have clean : siteRowFaults (siteStateParams src) rowDerives st r args = [] :=
      h.kept [] name r args ty acts rfl
    have decided : ∀ occ, undecided st r args occ = false := by
      intro occ
      unfold undecided
      rw [clean]
      simp
    unfold taken
    dsimp only
    split
    · split
      · rw [decided]
        simp
      · rfl
    · rfl
  | _ => rfl

theorem EdgeFormed.tail {st : SiteState src} {act : Act (siteStateSetting src)}
    {acts : List (Act (siteStateSetting src))} (h : EdgeFormed st (act :: acts)) : EdgeFormed (siteAct st act) acts :=
  ⟨fun before next after eq => h.formed (act :: before) next after (congrArg (List.cons act) eq),
    fun before name r args ty after eq => h.kept (act :: before) name r args ty after (congrArg (List.cons act) eq)⟩

/-- On such an edge the caller speaks of the written acts alone. -/
theorem EdgeFormed.performs {st : SiteState src} {act : Act (siteStateSetting src)}
    {acts : List (Act (siteStateSetting src))} (h : EdgeFormed st (act :: acts))
    {a b c : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop}
    (free : st.has "%quotient bound" = false)
    (one : ∀ v, prior v → CoversUnder _ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken _ st (v.supply batch) a b act)
    (runs : ∀ v w, CoversUnder _ st a v → KeepsInputs st v w → FromAct st act a b prior w →
      CoversUnder _ (st.perform act) b w → Runs st act v w)
    (rest : Performs (siteAct st act) acts b c (FromAct st act a b prior) out) :
    Performs st (act :: acts) a c prior out := by
  have same := h.ordinary
  refine .cons st act acts a b c prior out ?_ free ?_ ?_ ?_
  · rw [same]
    exact h.formed [] act acts rfl
  · rw [same]
    exact one
  · rw [same]
    exact runs
  · rw [same]
    exact rest

/-- Every step keeps the arrival covered, and the facts it records beside
its ordinary act are formed and true. The caller gives the operands' values
and the result of each operation. -/
theorem performs_covered (laws : StateLaws (siteStateSetting src)) {st : SiteState src}
    {acts : List (Act (siteStateSetting src))} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} (run : Performs st acts a b prior out) {v : SValuation}
    (wf : st.WellFormed = true) (typed : RowsTyped st v) (input : prior v) (cover : CoversUnder _ st a v)
    (folds : StoresFold a) :
    ∃ w, out w ∧ KeepsInputs st v w ∧ (siteActs st acts).WellFormed = true ∧ RowsTyped (siteActs st acts) w ∧
      CoversUnder _ (siteActs st acts) b w ∧ StoresFold b ∧ Steps st acts a b v w := by
  induction run generalizing v with
  | nil s a prior => exact ⟨v, input, fun _ _ => rfl, wf, typed, cover, folds, .nil _ _ _⟩
  | cons s act acts a b c prior out formed free one runs rest ih =>
    obtain ⟨batch, fresh, act_⟩ := one v input cover
    have supplied := coversUnder_supply batch fresh cover
    obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws wf formed supplied act_
    obtain ⟨sub, ordinary⟩ := Identities.perform_ok laws wf formed
    have from_ : FromAct s (taken s act) a b prior u := ⟨v, batch, input, cover, fresh, act_, output⟩
    have keeps : KeepsInputs s v u := by
      intro n hn
      have eq := output.1 n hn
      rw [evalAll_supply v s batch fresh] at eq
      exact eq
    have given := runs v u cover keeps from_ raw
    have typed := typed.took (FromAct.took from_ cover raw)
    have next := siteAct_wf ordinary (records_formed laws wf formed)
    have covered := siteAct_covered raw
      (records_true laws wf formed free typed cover folds keeps raw given)
    have still := siteAct_typed laws wf formed typed keeps raw given
    obtain ⟨entry, constants⟩ := act_keepsConstants act_
    obtain ⟨w, done, kept, last, types, after, folded, steps⟩ :=
      ih next still from_ covered (storesFold_kept folds entry constants)
    refine ⟨w, done, ?_, last, types, after, folded, .cons fresh act_ output next covered steps⟩
    have inside : ∀ n ∈ s.nodes, n ∈ (siteAct s act).nodes := by
      rw [siteAct_nodes]
      exact sub
    exact fun n hn => (keeps n hn).trans (Identities.keeps_down wf next inside kept n hn)
  | known s act acts a b c prior x h out formed free value one runs rest ih =>
    obtain ⟨batch, fresh, act_, content⟩ := one v input cover
    have supplied := coversUnder_supply batch fresh cover
    obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws wf formed supplied act_
    obtain ⟨sub, ordinary⟩ := Identities.perform_ok laws wf formed
    have from_ : FromKnown s (taken s act) a b prior x h u :=
      ⟨⟨v, batch, input, cover, fresh, act_, output⟩, (output.2 x value).symm.trans content⟩
    have keeps : KeepsInputs s v u := by
      intro n hn
      have eq := output.1 n hn
      rw [evalAll_supply v s batch fresh] at eq
      exact eq
    have given := runs v u cover keeps from_ raw
    have typed := typed.took (FromAct.took from_.1 cover raw)
    have next := siteAct_wf ordinary (records_formed laws wf formed)
    have covered := siteAct_covered raw
      (records_true laws wf formed free typed cover folds keeps raw given)
    have still := siteAct_typed laws wf formed typed keeps raw given
    obtain ⟨entry, constants⟩ := act_keepsConstants act_
    obtain ⟨w, done, kept, last, types, after, folded, steps⟩ :=
      ih next still from_ covered (storesFold_kept folds entry constants)
    refine ⟨w, done, ?_, last, types, after, folded, .cons fresh act_ output next covered steps⟩
    have inside : ∀ n ∈ s.nodes, n ∈ (siteAct s act).nodes := by
      rw [siteAct_nodes]
      exact sub
    exact fun n hn => (keeps n hn).trans (Identities.keeps_down wf next inside kept n hn)

/-- A run of steps keeps the nodes of its first state. -/
theorem performs_nodes (laws : StateLaws (siteStateSetting src)) {st : SiteState src}
    {acts : List (Act (siteStateSetting src))} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} (run : Performs st acts a b prior out) (wf : st.WellFormed = true) :
    ∀ n ∈ st.nodes, n ∈ (siteActs st acts).nodes := by
  induction run with
  | nil => exact fun _ hn => hn
  | cons s act acts a b c prior out formed _ _ _ _ ih =>
    obtain ⟨sub, ordinary⟩ := Identities.perform_ok laws wf formed
    intro n hn
    refine ih (siteAct_wf ordinary (records_formed laws wf formed)) n ?_
    rw [siteAct_nodes]
    exact sub n hn
  | known s act acts a b c prior x h out formed _ _ _ _ _ ih =>
    obtain ⟨sub, ordinary⟩ := Identities.perform_ok laws wf formed
    intro n hn
    refine ih (siteAct_wf ordinary (records_formed laws wf formed)) n ?_
    rw [siteAct_nodes]
    exact sub n hn

#print axioms siteAct_typed
#print axioms performs_covered

end Kernel.SiteSteps
