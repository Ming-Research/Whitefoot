module

public import Whitefoot.SiteResultTruth

/-! # The applications a site names denote the result [OP-17]

Beside the facts of its row, an operation records that its result is one with
the application written as a term. An operand of that term may be an earlier
application, found among the facts of the state as one with the operand. Such
a fact gives equal values. That it also gives equal types is a condition of
the state, `RowsTyped`: a row takes a value only at the type of its operand. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend QuotientProof OperationFacts L3

/-! ## The types a state gives its names -/

section Types

variable {σ : RelSetting}

mutual
/-- A term keeps its type where more names have one. -/
theorem typeOf_mono {T U : String → Option σ.Ty} (more : ∀ x t, T x = some t → U x = some t) :
    ∀ (t : Term) (ty : σ.Ty), typeOf σ T t = some ty → typeOf σ U t = some ty
  | .lit .., _, h => by
    simp only [typeOf] at h ⊢
    exact h
  | .flt .., _, h => by
    simp only [typeOf] at h ⊢
    exact h
  | .name x, ty, h => by
    simp only [typeOf] at h ⊢
    exact more x ty h
  | .entry t, ty, h => by
    simp only [typeOf] at h ⊢
    exact typeOf_mono more t ty h
  | .field t _, _, h => by
    simp only [typeOf] at h ⊢
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨a, typeOf_mono more t a ha, rest⟩
  | .payload t _ _, _, h => by
    simp only [typeOf] at h ⊢
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨a, typeOf_mono more t a ha, rest⟩
  | .deref t, _, h => by
    simp only [typeOf] at h ⊢
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨a, typeOf_mono more t a ha, rest⟩
  | .index t _, _, h => by
    simp only [typeOf] at h ⊢
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨a, typeOf_mono more t a ha, rest⟩
  | .measure t _, _, h => by
    simp only [typeOf] at h ⊢
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨a, typeOf_mono more t a ha, rest⟩
  | .row _ tys args, _, h => by
    simp only [typeOf] at h ⊢
    cases names : tys.mapM σ.named with
    | none =>
      rw [names] at h
      cases h
    | some ts =>
      cases types : typesOf σ T args with
      | none =>
        rw [names, types] at h
        cases h
      | some ats =>
        rw [names, types] at h
        rw [typesOf_mono more args ats types]
        exact h
  | .add a _, ty, h => by
    simp only [typeOf] at h ⊢
    exact typeOf_mono more a ty h
  | .sub a _, ty, h => by
    simp only [typeOf] at h ⊢
    exact typeOf_mono more a ty h
  | .mul a _, ty, h => by
    simp only [typeOf] at h ⊢
    exact typeOf_mono more a ty h

theorem typesOf_mono {T U : String → Option σ.Ty} (more : ∀ x t, T x = some t → U x = some t) :
    ∀ (ts : Terms) (tys : List σ.Ty), typesOf σ T ts = some tys → typesOf σ U ts = some tys
  | .nil, _, h => by
    simp only [typesOf] at h ⊢
    exact h
  | .cons t r, _, h => by
    simp only [typesOf] at h ⊢
    cases first : typeOf σ T t with
    | none =>
      rw [first] at h
      cases h
    | some ty =>
      cases rest : typesOf σ T r with
      | none =>
        rw [first, rest] at h
        cases h
      | some tys =>
        rw [first, rest] at h
        rw [typeOf_mono more t ty first, typesOf_mono more r tys rest]
        exact h
end

end Types

/-- The type of a name in a state: that of its node, or of the constant it
names. -/
def typing {σ : StateSetting} (st : State σ) (x : String) : Option σ.Ty :=
  match st.tyOf x with
  | some ty => some ty
  | none => (σ.constant x).map (·.1)

theorem entry_type {σ : StateSetting} {memo : List (String × Option Held)} {n : SNode σ}
    {e : RootEntry σ.toRelSetting} (h : frameEntry σ memo n = some e) : e.ty = n.ty := by
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | val sv =>
    unfold frameEntry at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | ver v => cases h

private theorem named_node {σ : StateSetting} {st : State σ} {x : String} {n : SNode σ}
    (h : st.node? x = some n) : n ∈ st.nodes ∧ n.name = x := by
  unfold State.node? at h
  exact ⟨List.mem_of_find?_eq_some h, eq_of_beq (List.find?_some (p := fun m : SNode σ => m.name == x) h)⟩

/-- A frame of the state types a name as the state does, where it types it. -/
theorem frame_typing {σ : StateSetting} {st : State σ} (wf : st.WellFormed = true)
    (memo : List (String × Option Held)) (entry now : Store) (history : σ.History) (x : String) (t : σ.Ty)
    (h : (frameOf σ st memo entry now history).tyOf x = some t) : typing st x = some t := by
  unfold RelFrame.tyOf at h
  rw [show List.lookup x (frameOf σ st memo entry now history).bound = none from rfl] at h
  dsimp only at h
  rw [frame_lookup memo entry now history (wf_parts wf).1 x] at h
  unfold typing State.tyOf
  cases node : st.node? x with
  | none =>
    rw [node] at h
    exact h
  | some n =>
    rw [node] at h
    rw [Option.bind_some] at h
    cases made : frameEntry σ memo n with
    | some e =>
      rw [made] at h
      exact (congrArg some (entry_type made)).symm.trans h
    | none =>
      rw [made] at h
      obtain ⟨mem, called⟩ := named_node node
      have absent := (wellFormed_iff.1 wf).noConst n mem
      obtain ⟨c, found, _⟩ := Option.map_eq_some_iff.mp h
      rw [called, found] at absent
      cases absent

/-- A state with more nodes types a name alike. -/
theorem typing_step {σ : StateSetting} {st next : State σ} (wf' : next.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ next.nodes) (x : String) (t : σ.Ty) (h : typing st x = some t) :
    typing next x = some t := by
  unfold typing at h ⊢
  cases here : st.tyOf x with
  | some ty =>
    rw [here] at h
    obtain ⟨n, node, type⟩ := node?_of_tyOf here
    obtain ⟨mem, called⟩ := named_node node
    have later := tyOf_of_mem (wf_parts wf').1 (sub n mem)
    rw [called, type] at later
    rw [later]
    exact h
  | none =>
    rw [here] at h
    cases later : next.tyOf x with
    | none => exact h
    | some ty =>
      obtain ⟨n, node, _⟩ := node?_of_tyOf later
      obtain ⟨mem, called⟩ := named_node node
      have absent := (wellFormed_iff.1 wf').noConst n mem
      obtain ⟨c, found, _⟩ := Option.map_eq_some_iff.mp h
      rw [called, found] at absent
      cases absent

variable {src : Source}

/-- A fact that names an earlier quotient or power has one type on both sides. -/
def RowTyped (st : SiteState src) (f : Fact) : Prop :=
  ∀ a op ts xs, f.source = .row → f.route = none → f.stated = .rel (.cmp .eq a (.row op ts xs)) →
    op = "/" ∨ op = "ishl" →
      ∃ T, typeOf (siteRelSetting src) (typing st) a = some T ∧
        typeOf (siteRelSetting src) (typing st) (.row op ts xs) = some T

/-- The facts whose condition the valuation meets are so typed. A fact of an
arm the run did not take need not be. -/
def RowsTyped (st : SiteState src) (w : SValuation) : Prop := ∀ f ∈ st.facts, w.holds f.cond = true → RowTyped st f

theorem RowsTyped.took {st : SiteState src} {v w : SValuation} (typed : RowsTyped st v) (same : w.took = v.took) :
    RowsTyped st w := by
  intro f mem holds
  refine typed f mem ?_
  unfold SValuation.holds at holds ⊢
  rwa [same] at holds

theorem RowTyped.step {st next : SiteState src} {f : Fact} (h : RowTyped st f) (wf' : next.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ next.nodes) : RowTyped next f := by
  intro a op ts xs source route stated known
  obtain ⟨T, left, right⟩ := h a op ts xs source route stated known
  exact ⟨T, typeOf_mono (typing_step wf' sub) _ _ left, typeOf_mono (typing_step wf' sub) _ _ right⟩

/-! ## A row applied to terms -/

/-- The rows a site names in an application. -/
def Named (o : Op) : Prop := o = .mul ∨ o = .div ∨ o = .ishl

/-- Terms with the values and types of a row's operands. -/
inductive ReadAll (fr : RelFrame (siteRelSetting src)) : List Term → List Owned → List Ty → Prop
  | nil : ReadAll fr [] [] []
  | cons {t : Term} {u : Owned} {T : Ty} {ts us Ts} : Read fr t u T → valAt T (Val.ofOwned u) = some u →
      ReadAll fr ts us Ts → ReadAll fr (t :: ts) (u :: us) (T :: Ts)

namespace ReadAll

variable {fr : RelFrame (siteRelSetting src)} {xs : List Term} {us : List Owned} {Ts : List Ty}

theorem types (h : ReadAll fr xs us Ts) :
    typesOf (siteRelSetting src) fr.tyOf (xs.foldr Terms.cons .nil) = some (Ts.map MT.owned) := by
  induction h with
  | nil => rfl
  | cons read _ _ ih =>
    simp only [List.foldr_cons, typesOf, read.type, ih]
    rfl

theorem values (h : ReadAll fr xs us Ts) :
    evalVals (siteRelSetting src) fr (xs.foldr Terms.cons .nil) = some (us.map Val.ofOwned) := by
  induction h with
  | nil => rfl
  | cons read _ _ ih =>
    simp only [List.foldr_cons, evalVals, read.value, ih]
    rfl

theorem length (h : ReadAll fr xs us Ts) : Ts.length = us.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem fits (h : ReadAll fr xs us Ts) :
    ((Ts.zip (us.map Val.ofOwned)).mapM fun (t, v) => valAt t v) = some us := by
  induction h with
  | nil => rfl
  | cons _ fit _ ih =>
    rw [List.map_cons, List.zip_cons_cons, List.mapM_cons]
    dsimp only
    rw [fit, ih]
    rfl

end ReadAll

private theorem owned_back : ∀ ts : List Ty, (ts.map MT.owned).mapM MT.ownedTy? = some ts
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, List.mapM_cons, owned_back ts]
    rfl

private theorem named_types : ∀ {ts : List String} {targs : List Ty}, ts.mapM numTyNamed? = some targs →
    ts.mapM (siteRelSetting src).named = some (targs.map MT.owned)
  | [], targs, h => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | s :: ts, targs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, one, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, more, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.mapM_cons, named_types more]
    change ((numTyNamed? s).map MT.owned).bind _ = _
    rw [one]
    rfl

private theorem selected_any (inv : Inventory) {o : Op} (known : Named o) (targs tys : List Ty) :
    o.select? inv [] targs tys = o.select? (Inventory.of []) [] targs tys := by
  rcases known with rfl | rfl | rfl
  · unfold Op.select?
    rw [rows_mul]
    rfl
  · unfold Op.select?
    rw [rows_div]
    rfl
  · unfold Op.select?
    rw [rows_ishl]
    rfl

private theorem applied {o : Op} (known : Named o) {targs tys : List Ty} {row : ScalarRow} {rt : Ty}
    (selected : o.select? (Inventory.of []) [] targs tys = some (row, rt)) (us : List Owned) :
    o.apply targs us = row.eval o targs us := by
  obtain ⟨mem, has, _⟩ := Op.select?_some selected
  have inside : row ∈ o.rows := by
    unfold Op.rows
    exact List.mem_filter.mpr ⟨mem, has⟩
  rcases known with rfl | rfl | rfl
  · obtain rfl := List.mem_singleton.mp (rows_mul ▸ inside)
    exact Op.apply_single rows_mul targs us
  · obtain rfl := List.mem_singleton.mp (rows_div ▸ inside)
    exact Op.apply_single rows_div targs us
  · obtain rfl := List.mem_singleton.mp (rows_ishl ▸ inside)
    exact Op.apply_single rows_ishl targs us

/-- What an occurrence of one of these rows gives: the row its spelling
names, its written types, and the result at its operands' values. -/
structure Applies (op : String) (ts : List String) (o : Op) (targs tys : List Ty) (row : ScalarRow) (rt : Ty)
    (us : List Owned) (z : Owned) : Prop where
  known : Named o
  spelled : OpFamily.ofSpelling? op = some (.op o)
  names : ts.mapM numTyNamed? = some targs
  selected : o.select? (Inventory.of []) [] targs tys = some (row, rt)
  value : row.eval o targs us = some z

section Apply

variable {op : String} {ts : List String} {o : Op} {targs tys : List Ty} {row : ScalarRow} {rt : Ty}
    {us : List Owned} {z : Owned} {xs : List Term}

theorem Applies.type (h : Applies op ts o targs tys row rt us z)
    {T : String → Option (siteRelSetting src).Ty}
    (types : typesOf (siteRelSetting src) T (xs.foldr Terms.cons .nil) = some (tys.map MT.owned)) :
    typeOf (siteRelSetting src) T (.row op ts (xs.foldr Terms.cons .nil)) = some (MT.owned rt) := by
  simp only [typeOf]
  rw [named_types h.names, types]
  change (match (targs.map MT.owned).mapM MT.ownedTy?, (tys.map MT.owned).mapM MT.ownedTy? with
    | some ts, some us => (opRowType (siteInput src).inv [] op ts us).map MT.owned
    | _, _ => none) = _
  rw [owned_back, owned_back]
  dsimp only
  unfold opRowType
  rw [h.spelled]
  dsimp only
  rw [selected_any _ h.known, h.selected]
  rfl

theorem Applies.read (h : Applies op ts o targs tys row rt us z) {fr : RelFrame (siteRelSetting src)}
    (reads : ReadAll fr xs us tys) : Read fr (.row op ts (xs.foldr Terms.cons .nil)) z rt := by
  refine ⟨h.type reads.types, ?_⟩
  simp only [evalVal]
  rw [named_types h.names, reads.types, reads.values]
  change (match (targs.map MT.owned).mapM MT.ownedTy?, (tys.map MT.owned).mapM MT.ownedTy? with
    | some ts, some us' => opRowValue op ts us' (us.map Val.ofOwned)
    | _, _ => none) = _
  rw [owned_back, owned_back]
  dsimp only
  unfold opRowValue
  rw [h.spelled]
  dsimp only
  rw [ite_eq_left (by rw [List.length_map, reads.length]; exact beq_self_eq_true _), reads.fits]
  dsimp only
  rw [applied h.known h.selected, h.value]
  rfl

/-- The result is an integer. -/
theorem Applies.integer (h : Applies op ts o targs tys row rt us z) : ∃ k, Val.ofOwned z = .int k := by
  obtain ⟨mem, has, _⟩ := Op.select?_some h.selected
  have inside : row ∈ o.rows := by
    unfold Op.rows
    exact List.mem_filter.mpr ⟨mem, has⟩
  have value := h.value
  unfold ScalarRow.eval at value
  rcases h.known with rfl | rfl | rfl
  · obtain rfl := List.mem_singleton.mp (rows_mul ▸ inside)
    split at value
    · split at value
      · cases value
        exact ⟨_, rfl⟩
      · cases value
    · cases value
  · obtain rfl := List.mem_singleton.mp (rows_div ▸ inside)
    split at value
    · split at value
      · cases value
        exact ⟨_, rfl⟩
      · cases value
    · cases value
  · obtain rfl := List.mem_singleton.mp (rows_ishl ▸ inside)
    split at value
    · split at value
      · cases value
        exact ⟨_, rfl⟩
      · cases value
    · cases value

/-- Both operands of a product or a quotient are integers. -/
theorem Applies.integers {u u' : Owned} (h : Applies op ts o targs tys row rt [u, u'] z)
    (two : o = .mul ∨ o = .div) : (∃ a, Val.ofOwned u = .int a) ∧ ∃ b, Val.ofOwned u' = .int b := by
  obtain ⟨mem, has, _⟩ := Op.select?_some h.selected
  have inside : row ∈ o.rows := by
    unfold Op.rows
    exact List.mem_filter.mpr ⟨mem, has⟩
  have value := h.value
  unfold ScalarRow.eval at value
  have pair : ∃ t a b, int2? [u, u'] = some (t, a, b) := by
    rcases two with rfl | rfl
    · obtain rfl := List.mem_singleton.mp (rows_mul ▸ inside)
      rw [show rowMul.decode .mul targs [u, u'] = int2? [u, u'] from rfl] at value
      cases got : int2? [u, u'] with
      | none =>
        rw [got] at value
        cases value
      | some d => exact ⟨d.1, d.2.1, d.2.2, rfl⟩
    · obtain rfl := List.mem_singleton.mp (rows_div ▸ inside)
      rw [show rowDiv.decode .div targs [u, u'] = int2? [u, u'] from rfl] at value
      cases got : int2? [u, u'] with
      | none =>
        rw [got] at value
        cases value
      | some d => exact ⟨d.1, d.2.1, d.2.2, rfl⟩
  obtain ⟨t, a, b, got⟩ := pair
  obtain ⟨inputs, _, _⟩ := int2?_some got
  obtain ⟨rfl, rfl⟩ : u = t.val a ∧ u' = t.val b := by simpa using inputs
  exact ⟨⟨a, rfl⟩, b, rfl⟩

end Apply

/-! ## The applications a state has for an operand -/

private theorem holds_parts {w : SValuation} {c d : Cond} (h : w.holds ((c ++ d).eraseDups) = true) :
    w.holds c = true ∧ w.holds d = true := by
  unfold SValuation.holds at h ⊢
  rw [List.all_eq_true] at h
  constructor
  · exact List.all_eq_true.mpr fun x mem => h x (List.mem_eraseDups.mpr (List.mem_append_left _ mem))
  · exact List.all_eq_true.mpr fun x mem => h x (List.mem_eraseDups.mpr (List.mem_append_right _ mem))

/-- An application that has a value has its operands' types there, and so the
type it has where more names have one. -/
private theorem row_type {σ : RelSetting} {fr : RelFrame σ} {U : String → Option σ.Ty}
    (more : ∀ x t, fr.tyOf x = some t → U x = some t) {op : String} {ts : List String} {xs : Terms} {v : Val}
    {ty : σ.Ty} (value : evalVal σ fr (.row op ts xs) = some v) (right : typeOf σ U (.row op ts xs) = some ty) :
    typeOf σ fr.tyOf (.row op ts xs) = some ty := by
  simp only [evalVal] at value
  simp only [typeOf] at right ⊢
  cases names : ts.mapM σ.named with
  | none =>
    rw [names] at value
    cases value
  | some targs =>
    cases types : typesOf σ fr.tyOf xs with
    | none =>
      rw [names, types] at value
      cases value
    | some ats =>
      rw [names, typesOf_mono more xs ats types] at right
      exact right

section Operands

variable {st next : SiteState src} {w : SValuation} {b : ArrivalAt (siteStateSetting src)}

/-- Under the condition of the fact, a term the facts of the state make one
with an integer operand has its type and its value. -/
theorem operand_through (wf' : next.WellFormed = true) (typed : RowsTyped st w)
    (sub : ∀ n ∈ st.nodes, n ∈ next.nodes) (more : ∀ f ∈ st.facts, f ∈ next.facts)
    (facts : FactsHold _ next w b.entry b.store b.history) {x : Term} {u : Owned} {T : Ty} {k : Int}
    (here : Read (frameOf _ next (evalAll _ w next) b.entry b.store b.history) x u T)
    (integer : Val.ofOwned u = .int k) {ops : List String} (known : ∀ o ∈ ops, o = "/" ∨ o = "ishl")
    {c : Cond} {y : Term} (mem : (c, y) ∈ Kernel.rowOperands st x ops) :
    w.holds c = true → typeOf (siteRelSetting src) (typing next) y = some (MT.owned T) ∧
      Read (frameOf _ next (evalAll _ w next) b.entry b.store b.history) y u T := by
  intro holds
  have typing_ := typeOf_mono (frame_typing wf' (evalAll _ w next) b.entry b.store b.history) x _ here.type
  unfold Kernel.rowOperands at mem
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
    exact ⟨typing_, here⟩
  obtain ⟨f, hf, eq⟩ := List.mem_filterMap.1 mem
  split at eq
  · rename_i a op ts xs source stated
    split at eq
    · rename_i chosen
      cases eq
      simp only [Bool.and_eq_true] at chosen
      obtain ⟨⟨plain, same⟩, listed⟩ := chosen
      have route : f.route = none := Option.isNone_iff_eq_none.mp plain
      have same := rel_term_beq_eq a x same
      subst same
      have which := known op (List.contains_iff_mem.mp listed)
      obtain ⟨T', left, right⟩ := (typed f hf holds).step wf' sub a op ts xs source route stated which
      have one : T' = MT.owned T := Option.some.inj (left.symm.trans typing_)
      subst one
      refine ⟨right, ?_⟩
      have truth := (facts f (more f hf) holds).1 (by
        unfold Fact.Selected
        rw [route]
        trivial)
      rw [stated] at truth
      have truth : evalRel (siteRelSetting src) (frameOf _ next (evalAll _ w next) b.entry b.store b.history)
        (.cmp .eq a (.row op ts xs)) = some true := truth
      have left_ := here.value
      rw [integer] at left_
      have value : evalVal (siteRelSetting src) (frameOf _ next (evalAll _ w next) b.entry b.store b.history)
          (.row op ts xs) = some (.int k) := by
        simp only [evalRel, left_] at truth
        cases val : evalVal (siteRelSetting src) (frameOf _ next (evalAll _ w next) b.entry b.store b.history)
            (.row op ts xs) with
        | none =>
          rw [val] at truth
          cases truth
        | some v =>
          rw [val] at truth
          cases v with
          | other _ => cases truth
          | int m =>
            have eq : k = m := of_decide_eq_true (Option.some.inj truth)
            rw [eq]
      refine ⟨?_, value.trans (congrArg some integer.symm)⟩
      exact row_type (σ := siteRelSetting src) (frame_typing wf' (evalAll _ w next) b.entry b.store b.history)
        value right
    · cases eq
  · cases eq

end Operands

/-! ## Truth of the recorded applications -/

theorem application_read {st next : SiteState src} {w : SValuation} {b : ArrivalAt (siteStateSetting src)}
    (wf' : next.WellFormed = true) (typed : RowsTyped st w)
    (sub : ∀ n ∈ st.nodes, n ∈ next.nodes) (more : ∀ f ∈ st.facts, f ∈ next.facts)
    (facts : FactsHold _ next w b.entry b.store b.history) {r : String} {o : Op} {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} {us : List Owned} {z : Owned} {xs : List Term}
    (spelled : OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o))
    (names : (rowKeyParts r).2.mapM numTyNamed? = some targs)
    (selected : o.select? (Inventory.of []) [] targs tys = some (row, rt)) (value : row.eval o targs us = some z)
    (reads : ReadAll (frameOf _ next (evalAll _ w next) b.entry b.store b.history) xs us tys)
    {c : Cond} {app : Term} (mem : (c, app) ∈ resultApplications st r xs) :
    Named o ∧ (w.holds c = true → typeOf (siteRelSetting src) (typing next) app = some (MT.owned rt) ∧
      Read (frameOf _ next (evalAll _ w next) b.entry b.store b.history) app z rt) := by
  have rise := typesOf_mono (σ := siteRelSetting src)
    (frame_typing wf' (evalAll _ w next) b.entry b.store b.history)
  unfold resultApplications at mem
  split at mem
  · rename_i key
    cases List.mem_singleton.1 mem
    rw [key, FactsExact.spell_ishl] at spelled
    cases spelled
    have app : Applies (rowKeyParts r).1 (rowKeyParts r).2 .ishl targs tys row rt us z :=
      ⟨.inr (.inr rfl), by rw [key]; exact FactsExact.spell_ishl, names, selected, value⟩
    exact ⟨.inr (.inr rfl), fun _ => ⟨app.type (rise _ _ reads.types), app.read reads⟩⟩
  · rename_i x y key
    obtain ⟨⟨d, y'⟩, hy, eq⟩ := List.mem_map.1 mem
    cases eq
    rw [key, FactsExact.spell_div] at spelled
    cases spelled
    cases reads with
    | cons rx fx tail =>
    cases tail with
    | cons ry fy tail =>
    cases tail
    have app : Applies (rowKeyParts r).1 (rowKeyParts r).2 .div targs _ row rt _ z :=
      ⟨.inr (.inl rfl), by rw [key]; exact FactsExact.spell_div, names, selected, value⟩
    obtain ⟨_, k, whole⟩ := app.integers (.inr rfl)
    refine ⟨.inr (.inl rfl), fun holds => ?_⟩
    obtain ⟨ty, val⟩ := operand_through wf' typed sub more facts ry whole
      (fun o mem => .inr (List.mem_singleton.1 mem)) hy holds
    refine ⟨app.type (xs := [x, y']) ?_, app.read (xs := [x, y']) (.cons rx fx (.cons val fy .nil))⟩
    have left := typeOf_mono (σ := siteRelSetting src)
      (frame_typing wf' (evalAll _ w next) b.entry b.store b.history) x _ rx.type
    simp only [List.foldr_cons, List.foldr_nil, typesOf, left, ty]
    rfl
  · rename_i x y key
    obtain ⟨⟨d, x'⟩, hx, inner⟩ := List.mem_flatMap.1 mem
    obtain ⟨⟨e, y'⟩, hy, eq⟩ := List.mem_filterMap.1 inner
    dsimp only at eq
    split at eq
    · cases eq
    cases eq
    rw [key, FactsExact.spell_mul] at spelled
    cases spelled
    cases reads with
    | cons rx fx tail =>
    cases tail with
    | cons ry fy tail =>
    cases tail
    have app : Applies (rowKeyParts r).1 (rowKeyParts r).2 .mul targs _ row rt _ z :=
      ⟨.inl rfl, by rw [key]; exact FactsExact.spell_mul, names, selected, value⟩
    obtain ⟨⟨j, first⟩, k, second⟩ := app.integers (.inl rfl)
    have ops : ∀ o ∈ ["/", "ishl"], o = "/" ∨ o = "ishl" := by simp
    refine ⟨.inl rfl, fun holds => ?_⟩
    obtain ⟨one, two⟩ := holds_parts holds
    obtain ⟨tx, vx⟩ := operand_through wf' typed sub more facts rx first ops hx one
    obtain ⟨ty, vy⟩ := operand_through wf' typed sub more facts ry second ops hy two
    refine ⟨app.type (xs := [x', y']) ?_, app.read (xs := [x', y']) (.cons vx fx (.cons vy fy .nil))⟩
    simp only [List.foldr_cons, List.foldr_nil, typesOf, tx, ty]
    rfl
  · cases mem

#print axioms application_read

private theorem fits {T : Ty} (numeric : Numeric T) {u : Owned} (typed : HasType (Inventory.of []) T u) :
    valAt T (Val.ofOwned u) = some u := by
  obtain ⟨n, hn⟩ := numeric
  have eq := Values.NumTy.ofTy?_ty hn
  subst eq
  cases n with
  | int i =>
    have typed : HasType (Inventory.of []) (.int i.bits i.signed) u := typed
    cases typed with
    | int _ _ _ _ => rfl
    | handle _ _ bad => exact absurd bad (Accumulate.int_release_ne _ i)
  | float f =>
    have typed : HasType (Inventory.of []) (.float f.width) u := typed
    cases typed with
    | float _ _ _ _ _ => rfl
    | handle _ _ bad =>
      have free : (rowOf (Inventory.of []) (.float f.width)).release ≠ .handle := by cases f <;> decide
      exact absurd bad free

private theorem reads_of {fr : RelFrame (siteRelSetting src)} : ∀ {xs : List Term} {us : List Owned} {Ts : List Ty},
    xs.length = us.length → Ts.length = us.length →
      (∀ (i : Nat) t u T, xs[i]? = some t → us[i]? = some u → Ts[i]? = some T →
        Read fr t u T ∧ valAt T (Val.ofOwned u) = some u) → ReadAll fr xs us Ts
  | [], [], [], _, _, _ => .nil
  | t :: xs, u :: us, T :: Ts, first, second, each =>
    have here := each 0 t u T rfl rfl rfl
    .cons here.1 here.2 (reads_of (Nat.succ.inj first) (Nat.succ.inj second)
      fun i t u T ht hu hT => each (i + 1) t u T ht hu hT)
  | [], _ :: _, _, first, _, _ => absurd first (by simp)
  | _ :: _, [], _, first, _, _ => absurd first (by simp)
  | _, [], _ :: _, _, second, _ => absurd second (by simp)
  | _, _ :: _, [], _, second, _ => absurd second (by simp)

/-- What a performed operation leaves for the facts beside it: a state that
keeps the earlier nodes and facts, its operands' terms read there, and its
result read under the name its value has. -/
structure Left (st : SiteState src) (name r : String) (args : List String) (occ : Occurrence) (rt : Ty)
    (b : ArrivalAt (siteStateSetting src)) (w : SValuation) (ws : List Owned) (z : Owned) : Prop where
  wf : (st.perform (.row name r args (MT.owned rt))).WellFormed = true
  nodes : ∀ n ∈ st.nodes, n ∈ (st.perform (.row name r args (MT.owned rt))).nodes
  facts : ∀ f ∈ st.facts, f ∈ (st.perform (.row name r args (MT.owned rt))).facts
  operands : ReadAll (frameOf _ (st.perform (.row name r args (MT.owned rt)))
    (evalAll _ w (st.perform (.row name r args (MT.owned rt)))) b.entry b.store b.history)
    (args.map st.termOf) ws occ.tys
  result : Read (frameOf _ (st.perform (.row name r args (MT.owned rt)))
    (evalAll _ w (st.perform (.row name r args (MT.owned rt)))) b.entry b.store b.history)
    (.name ((st.perform (.row name r args (MT.owned rt))).canon name)) z rt

theorem performed_left (laws : StateLaws (siteStateSetting src)) {st : SiteState src} {name r : String}
    {args : List String} {occ : Occurrence} {row : ScalarRow} {rt : Ty}
    (b : ArrivalAt (siteStateSetting src)) {v w : SValuation} {ws : List Owned} {z : Owned}
    (wf : st.WellFormed = true) (formed : (Act.row name r args (MT.owned rt)).formedIn st = true)
    (kept : KeepsInputs st v w)
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt))
    (loud : silent occ.op rt = false)
    (run : Performed st name r args (MT.owned rt) occ row rt v w ws z) : Left st name r args occ rt b w ws z := by
  obtain ⟨_, count, held, value, content⟩ := run
  obtain ⟨sub, wf'⟩ := Identities.perform_ok laws wf formed
  have parts : (st.fresh name && args.all st.readsVal && st.operandTypes r (args.map st.canon)) = true := formed
  simp only [Bool.and_eq_true] at parts
  obtain ⟨⟨fresh, reads⟩, operandTypes⟩ := parts
  have more := (applyRow_wf (ty := MT.owned rt) laws (wellFormed_iff.1 wf) (fresh_name fresh)
    (List.all_eq_true.1 reads) operandTypes).1.adds.facts
  obtain ⟨n, ys, found⟩ := DescribeProof.applyRow_found laws wf fresh r args (MT.owned rt)
  have foundMem : n ∈ (st.perform (.row name r args (MT.owned rt))).nodes := found.mem
  have called : n.name = (st.perform (.row name r args (MT.owned rt))).canon name := found.called
  have types := (readOccurrence_spec read).2.2.1
  have loud_ : occ.op.isChecked = true ∨ rt ≠ Ty.bool := by
    cases checked : occ.op.isChecked with
    | true => exact .inl rfl
    | false =>
      refine .inr fun eq => ?_
      rw [eq] at loud
      have quiet : (!occ.op.isChecked && true) = false := loud
      rw [checked] at quiet
      cases quiet
  have numeric := (loud_types selected loud_).1
  have operands := operands_typed read numeric count held
  refine ⟨wf', sub, more, ?_, ?_⟩
  · refine reads_of (by rw [List.length_map, count]) operands.1 fun i t u T ht hu hT => ?_
    rw [List.getElem?_map] at ht
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨y, hy, type⟩ := mapM_get types hT
    rw [hx] at hy
    cases hy
    exact ⟨operand_read wf wf' sub kept (List.all_eq_true.mp reads x (List.mem_of_getElem? hx))
      (held x u (zip_mem hx hu)) type b.entry b.store b.history,
      fits (numeric T (List.mem_of_getElem? hT)) (operands.2 (T, u) (zip_mem hT hu))⟩
  · rw [← called] at content ⊢
    exact node_read wf' foundMem found.kind content found.type b.entry b.store b.history

/-- The recorded facts of a step are true in the state its ordinary act
left. The caller gives the values of the operands and of the result. -/
theorem records_true (laws : StateLaws (siteStateSetting src)) {st : SiteState src}
    {act : Act (siteStateSetting src)} {a b : ArrivalAt (siteStateSetting src)} {v w : SValuation}
    (wf : st.WellFormed = true) (formed : (taken st act).formedIn st = true)
    (free : st.has "%quotient bound" = false) (typed : RowsTyped st w)
    (cover : CoversUnder _ st a v) (folds : StoresFold a) (kept : KeepsInputs st v w)
    (raw : CoversUnder _ (st.perform (taken st act)) b w)
    (run : ∀ name r args ty occ row rt, act = .row name r args ty →
      readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ →
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) →
      silent occ.op rt = false → undecided st r args occ = false →
      name ≠ "%quotient bound" ∧ ∃ ws z, Performed st name r args ty occ row rt v w ws z) :
    ∀ f, Records st act f → FactTrue (st.perform (taken st act)) b w f := by
  intro f record
  cases record with
  | @row name r args ty occ row rt _ read selected quiet open_ _ made =>
    have ordinary : taken st (.row name r args ty) = .row name r args ty := by
      simp only [taken, read, selected, quiet, open_, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [ordinary] at formed raw ⊢
    obtain ⟨apart, ws, z, performed⟩ := run name r args ty occ row rt rfl read selected quiet open_
    cases made with
    | @result i s route mem =>
      intro holds
      refine ⟨fun picked => ?_, fun bad => by cases bad⟩
      refine results_true laws wf formed free apart cover folds kept read selected quiet performed mem ?_
      intro x k eq
      subst eq
      exact picked
    | @application i c app mem =>
      intro holds
      refine ⟨fun _ => ?_, fun bad => by cases bad⟩
      obtain rfl := performed.result
      have left := performed_left laws b wf formed kept read selected quiet performed
      obtain ⟨spelled, names, _⟩ := readOccurrence_spec read
      obtain ⟨known, here⟩ := application_read left.wf typed left.nodes left.facts raw.2.2.2.2 spelled names
        selected performed.value left.operands mem
      obtain ⟨k, integer⟩ := Applies.integer ⟨known, spelled, names, selected, performed.value⟩
      have first := left.result.value
      have second := (here holds).2.value
      rw [integer] at first second
      change evalRel (siteRelSetting src) _ (.cmp .eq (.name _) app) = some true
      simp only [evalRel, first, second]
      exact congrArg some (decide_eq_true rfl)

#print axioms records_true

end Kernel.SiteSteps
