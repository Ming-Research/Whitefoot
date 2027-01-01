module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.SafetyProof.SiteTaken
public import Whitefoot.StateReadingProof
public import Whitefoot.DescribeProof.Expressions.OperandTrees

/-!
# The type the source gives an operation is the one its row gives [OP-17]

A site types an expression that applies an operation in one of two ways: an
unchecked infix operation by its left operand, and every other operation by the
row of the table its operand types select. The facts of an operation are
recorded where its result is an integer or it is checked. There both give the
type of the selected row (`applied_result`). So no run is needed to know the
type an operation's value is recorded at.
-/

@[expose] public section


namespace Kernel.SiteResults

open DescribeProof DescribeProof.RootTypes

/-! ## A row over two operands with an integer result -/

/-- An integer result of a row over two operands has the first operand's type. -/
private def First (row : ScalarRow) : Prop :=
  ∀ (inv : Inventory) (ctx : List Bound) (op : Op) (targs : List Ty) (t u : Ty) (b : Nat) (s : Bool),
    row.admits inv ctx op targs [t, u] = some (.int b s) → t = .int b s

/-- A result type that is an integer only as the operand's own. -/
private def Back (res : Ty → Ty) : Prop := ∀ t b s, res t = .int b s → t = .int b s

private theorem bool_int {b : Nat} {s : Bool} : Ty.bool ≠ .int b s := by
  intro h
  unfold Ty.bool Ty.prelude at h
  cases h

private theorem result_int {t e : Ty} {b : Nat} {s : Bool} : Ty.result t e ≠ .int b s := by
  intro h
  unfold Ty.result Ty.prelude at h
  cases h

private theorem same : Back id := fun _ _ _ h => h
private theorem bool : Back fun _ => Ty.bool := fun _ _ _ h => absurd h bool_int
private theorem result (e : Ty) : Back fun t => Ty.result t e := fun _ _ _ h => absurd h result_int

private theorem int2 (res : Ty → Ty) (back : Back res) {row : ScalarRow}
    (is : row.admits = admitsInt2 res) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  unfold admitsInt2 at h
  dsimp only at h
  split at h
  · exact back _ _ _ (Option.some.inj h)
  · cases h

private theorem shift (res : Ty → Ty) (back : Back res) {row : ScalarRow}
    (is : row.admits = admitsShift res) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  unfold admitsShift at h
  dsimp only at h
  split at h
  · exact back _ _ _ (Option.some.inj h)
  · cases h

private theorem float (k : Nat) (res : Ty → Ty) (back : Back res) {row : ScalarRow}
    (is : row.admits = admitsFloat k res) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  unfold admitsFloat at h
  dsimp only at h
  split at h
  · exact back _ _ _ (Option.some.inj h)
  · cases h

private theorem truth (k : Nat) {row : ScalarRow} (is : row.admits = admitsBool k) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  unfold admitsBool at h
  dsimp only at h
  split at h
  · exact absurd (Option.some.inj h) bool_int
  · cases h

private theorem int1 (res : Ty → Ty) {row : ScalarRow} (is : row.admits = admitsInt1 res) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  simp [admitsInt1] at h

private theorem signed1 (res : Ty → Ty) {row : ScalarRow} (is : row.admits = admitsSigned1 res) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  simp [admitsSigned1] at h

private theorem bswap : First rowIbswap := by
  intro inv ctx op targs t u b s h
  simp [rowIbswap, admitsBswap] at h

private theorem equal : First rowEq := by
  intro inv ctx op targs t u b s h
  change admitsEq inv ctx op targs [t, u] = some (.int b s) at h
  unfold admitsEq at h
  dsimp only at h
  split at h
  · exact absurd (Option.some.inj h) bool_int
  · cases h

private theorem converted (k : ConvClass) {row : ScalarRow}
    (is : row.admits = admitsConv (selectsClass k)) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  simp [admitsConv] at h

private theorem any_converted (ok : NumTy → NumTy → Bool) (res : Ty → Ty) {row : ScalarRow}
    (is : row.admits = admitsAnyConv ok res) : First row := by
  intro inv ctx op targs t u b s h
  rw [is] at h
  simp [admitsAnyConv] at h

private theorem reinterpret_int : First rowReinterpretInt := by
  intro inv ctx op targs t u b s h
  simp [rowReinterpretInt] at h

private theorem reinterpret_float : First rowReinterpretFloat := by
  intro inv ctx op targs t u b s h
  simp [rowReinterpretFloat] at h

private theorem constant : First rowFconst := by
  intro inv ctx op targs t u b s h
  simp [rowFconst] at h

private theorem converted_checked : First rowCvtChecked :=
  any_converted (fun _ _ => true) (fun d => Ty.result d Ty.narrowError) (by unfold rowCvtChecked; rfl)
private theorem converted_defined : First rowCvtDefined :=
  any_converted (fun _ _ => true) (fun _ => Ty.bool) (by unfold rowCvtDefined; rfl)
private theorem converted_wrap : First rowCvtWrap :=
  any_converted (fun s d => s.isInt && d.isInt) id (by unfold rowCvtWrap; rfl)
private theorem converted_nearest : First rowCvtNearest :=
  any_converted (fun _ d => !d.isInt) id (by unfold rowCvtNearest; rfl)

private theorem exact_first : ∀ row ∈ exactRows, First row := by
  intro row mem
  simp only [exactRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact int2 id same rfl
    | exact int2 _ bool rfl
    | exact int2 _ (result Ty.overflow) rfl
    | exact int2 _ (result Ty.divError) rfl
    | exact signed1 _ rfl
    | exact shift id same rfl
    | exact shift _ bool rfl

private theorem other_first : ∀ row ∈ intOtherRows, First row := by
  intro row mem
  simp only [intOtherRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact int2 id same rfl
    | exact int2 _ bool rfl
    | exact signed1 _ rfl
    | exact int1 _ rfl
    | exact shift id same rfl
    | exact bswap

private theorem rest_first : ∀ row ∈ restRows, First row := by
  intro row mem
  simp only [restRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact equal
    | exact truth _ rfl
    | exact float 1 id same rfl
    | exact float 2 id same rfl
    | exact float 2 _ bool rfl
    | exact float 3 id same rfl
    | exact converted _ rfl
    | exact converted_checked
    | exact converted_defined
    | exact converted_wrap
    | exact converted_nearest
    | exact reinterpret_int
    | exact reinterpret_float
    | exact constant

/-- **An integer result over two operands has the first operand's type.** -/
theorem first_type {inv : Inventory} {ctx : List Bound} {o : Op} {targs : List Ty} {t u : Ty} {row : ScalarRow}
    {b : Nat} {s : Bool} (selected : o.select? inv ctx targs [t, u] = some (row, .int b s)) : t = .int b s := by
  obtain ⟨mem, _, admitted⟩ := Op.select?_some selected
  rcases scalarRows_grouped row mem with h | h | h
  · exact exact_first row h _ _ _ _ _ _ _ _ admitted
  · exact other_first row h _ _ _ _ _ _ _ _ admitted
  · exact rest_first row h _ _ _ _ _ _ _ _ admitted

/-! ## The operations with a `Bool` result that a comparison or a truth row names -/

private def truthOps : List Op := [.eq, .ne, .lt, .le, .gt, .ge, .band, .bor, .bxor, .bnot]

private theorem int2_bool {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty} {rt : Ty}
    (h : admitsInt2 (fun _ => Ty.bool) inv ctx o targs tys = some rt) : rt = Ty.bool := by
  unfold admitsInt2 at h
  split at h
  · split at h
    · exact (Option.some.inj h).symm
    · cases h
  · cases h

private theorem bool_bool {k : Nat} {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty} {rt : Ty}
    (h : admitsBool k inv ctx o targs tys = some rt) : rt = Ty.bool := by
  unfold admitsBool at h
  dsimp only at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

private theorem truth_result {inv : Inventory} {o : Op} (mem : o ∈ truthOps) {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} (selected : o.select? inv [] targs tys = some (row, rt)) :
    o.isChecked = false ∧ rt = Ty.bool := by
  obtain ⟨inside, has, admitted⟩ := Op.select?_some selected
  have here : row ∈ o.rows := List.mem_filter.mpr ⟨inside, has⟩
  simp only [truthOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowEq] from here)
    exact ⟨rfl, Values.admitsEq_rt (o := .eq) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowEq] from here)
    exact ⟨rfl, Values.admitsEq_rt (o := .ne) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowOrder] from here)
    exact ⟨rfl, int2_bool (inv := inv) (ctx := []) (o := .lt) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowOrder] from here)
    exact ⟨rfl, int2_bool (inv := inv) (ctx := []) (o := .le) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowOrder] from here)
    exact ⟨rfl, int2_bool (inv := inv) (ctx := []) (o := .gt) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowOrder] from here)
    exact ⟨rfl, int2_bool (inv := inv) (ctx := []) (o := .ge) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowBool2] from here)
    exact ⟨rfl, bool_bool (inv := inv) (ctx := []) (o := .band) (k := 2) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowBool2] from here)
    exact ⟨rfl, bool_bool (inv := inv) (ctx := []) (o := .bor) (k := 2) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowBool2] from here)
    exact ⟨rfl, bool_bool (inv := inv) (ctx := []) (o := .bxor) (k := 2) admitted⟩
  · obtain rfl := List.mem_singleton.1 (show row ∈ [rowBnot] from here)
    exact ⟨rfl, bool_bool (inv := inv) (ctx := []) (o := .bnot) (k := 1) admitted⟩

private theorem truth_spelled : ∀ ws ∈ [["==", "!=", "<", "<=", ">", ">="], ["band", "bor", "bxor", "bnot"]],
    ∀ w ∈ ws, ∃ o ∈ truthOps, OpFamily.ofSpelling? w = some (.op o) := by decide +kernel

/-- A comparison or a truth row records no facts. -/
private theorem truth_silent {ws : List String}
    (listed : ws ∈ [["==", "!=", "<", "<=", ">", ">="], ["band", "bor", "bxor", "bnot"]]) {w : String} (mem : w ∈ ws)
    {o : Op} (spelled : OpFamily.ofSpelling? w = some (.op o)) {targs tys : List Ty} {row : ScalarRow} {rt : Ty}
    (selected : o.select? (Inventory.of []) [] targs tys = some (row, rt))
    (loud : QuotientProof.silent o rt = false) : False := by
  obtain ⟨p, inside, is⟩ := truth_spelled ws listed w mem
  rw [spelled] at is
  cases is
  obtain ⟨plain, rfl⟩ := truth_result inside selected
  unfold QuotientProof.silent at loud
  rw [plain] at loud
  cases loud

/-! ## The names of the source's operations and types -/

/-- What an operator writes is one of its spellings. -/
private theorem spelled_word {n : String} {ws : List String} (is : DeliveryProof.rhsIs n (.alt (ws.map Ebnf.k)) = true)
    {l : List Tree} (h : RootTypes.Derived (.node n l)) :
    String.join ((Tree.node n l).tokens.map (·.text)) ∈ ws := by
  obtain ⟨pr, hp, shape⟩ := h
  rw [DeliveryProof.rhs_of is hp] at shape
  cases shape with
  | alt mem shape =>
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 mem
    have shape : Shapes (.term (.fixed w)) l := shape
    cases shape with
    | @term _ t sat =>
      have text : t.text = w := eq_of_beq (show (t.text == w) = true from sat)
      have key : String.join ((Tree.node n [.leaf t]).tokens.map (·.text)) = w := by
        rw [← text]
        show String.join [t.text] = t.text
        simp [String.join]
      rw [key]
      exact hw

private theorem unit_unnamed : numTyNamed? "unit" = none := by decide +kernel
private theorem bool_unnamed : numTyNamed? "Bool" = none := by decide +kernel

/-- A numeric type argument reads alike in the row's key and in the source. -/
private theorem named_type {s : String} {t u : Ty} (key : numTyNamed? s = some t) (read : firstCaseTyOf [s] = some u) :
    t = u := by
  unfold firstCaseTyOf at read
  dsimp only at read
  split at read
  · next n b sg found =>
    cases read
    have name : n = s := by simpa using List.find?_some found
    have both := intSuffixes_named _ (List.mem_of_find?_eq_some found)
    dsimp only at both
    rw [name, key] at both
    exact Option.some.inj both
  · split at read
    · next is =>
      rw [eq_of_beq is, unit_unnamed] at key
      cases key
    · split at read
      · next is =>
        rw [eq_of_beq is, bool_unnamed] at key
        cases key
      · cases read

private theorem named_types : ∀ {ss : List String} {ts us : List Ty}, ss.mapM numTyNamed? = some ts →
    ss.mapM (fun s => firstCaseTyOf [s]) = some us → ts = us
  | [], ts, us, key, read => by
    rw [List.mapM_nil] at key read
    cases key
    cases read
    rfl
  | s :: ss, ts, us, key, read => by
    rw [List.mapM_cons] at key read
    obtain ⟨t, one, key⟩ := Option.bind_eq_some_iff.1 key
    obtain ⟨ts', more, key⟩ := Option.bind_eq_some_iff.1 key
    obtain ⟨u, one', read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨us', more', read⟩ := Option.bind_eq_some_iff.1 read
    cases key
    cases read
    rw [named_type one one', named_types more more']

/-- A checked operation selects the same row in every inventory. -/
private theorem select_checked (inv : Inventory) {o : Op} (checked : o.isChecked = true) (targs tys : List Ty) :
    o.select? inv [] targs tys = o.select? (Inventory.of []) [] targs tys := by
  unfold Op.select?
  cases o <;> first
    | (cases checked; done)
    | rw [show Op.rows .addChecked = [rowChecked3] from rfl] <;> rfl
    | rw [show Op.rows .subChecked = [rowChecked3] from rfl] <;> rfl
    | rw [show Op.rows .mulChecked = [rowChecked3] from rfl] <;> rfl
    | rw [show Op.rows .divChecked = [rowCheckedDiv] from rfl] <;> rfl
    | rw [show Op.rows .remChecked = [rowCheckedDiv] from rfl] <;> rfl
    | rw [show Op.rows .inegChecked = [rowChecked1] from rfl] <;> rfl
    | rw [show Op.rows .iabsChecked = [rowChecked1] from rfl] <;> rfl
    | rw [show Op.rows .cvtChecked = [rowCvtChecked] from rfl] <;> rfl

/-! ## The expression -/

private theorem mapM_same {A B : Type} {f g : A → Option B} : ∀ {l : List A}, (∀ a ∈ l, f a = g a) →
    l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
      mapM_same fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem mapM_over {A B C : Type} (f : A → B) (g : B → Option C) : ∀ l : List A,
    (l.map f).mapM g = l.mapM fun a => g (f a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_over f g l]

variable {d : SiteTypes} {prm : RowParams} {src : Source} {caller : String} {env : List (String × MT)}

private theorem atom_expr {a : Tree} (is : a.prod = "atom") :
    d.expr prm src caller env (atomExpr a) = atomTyWith d.base.field env a := by
  obtain ⟨ak, rfl⟩ := node_of is (by decide)
  have whole : instanceOf? prm src caller none (atomExpr (.node "atom" ak)) = none := rfl
  unfold SiteTypes.expr
  rw [whole]
  rfl

private theorem owned_of {t : MT} {u : Ty} (h : t.ownedTy? = some u) : t = .owned u := by
  cases t with
  | owned _ =>
    cases h
    rfl
  | ref _ => cases h
  | unread _ => cases h

/-- **The reading of a site types an operation whose facts it records by the row
its operand types select.** -/
theorem applied_result
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    {ks : List Tree} (derived : ∀ k ∈ ks, k.prod ∈ exprNames → RootTypes.Each RootTypes.Derived k)
    (keys : ∀ ck row, ks = [.node "call" ck] → resolveCall prm src (.node "call" ck) = .operation row →
      rowKeyParts (rowKeyOf row (callTargs ck)) = (row, callTargs ck))
    {r : String} {args : List Tree} (applied : rowApplied prm src (.node "expr" ks) = some (r, args))
    (atoms : ∀ a ∈ args, a.prod = "atom")
    {ty : MT} (typed : d.expr prm src caller env (.node "expr" ks) = some ty)
    {tys targs : List Ty}
    (operands : args.mapM (fun a => (d.expr prm src caller env (atomExpr a)).bind MT.ownedTy?) = some tys)
    {o : Op} (spelled : OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o))
    (named : (rowKeyParts r).2.mapM numTyNamed? = some targs)
    {row : ScalarRow} {rt : Ty} (selected : o.select? (Inventory.of []) [] targs tys = some (row, rt))
    (loud : QuotientProof.silent o rt = false) : ty = MT.owned rt := by
  have read : args.mapM (fun a => (atomTyWith d.base.field env a).bind MT.ownedTy?) = some tys := by
    rw [← operands]
    exact mapM_same fun a ha => by rw [atom_expr (atoms a ha)]
  have key := applied_key derived applied
  unfold rowApplied at applied
  dsimp only at applied
  split at applied
  · next a op b hk =>
    have hk : ks = [a, .node "infix_tail" [op, b]] := hk
    subst hk
    cases applied
    rcases key with ⟨ck, bad⟩ | key
    · simp at bad
    rw [key] at spelled named
    have spelled : OpFamily.ofSpelling? (String.join (op.tokens.map (·.text))) = some (.op o) := spelled
    have named : some ([] : List Ty) = some targs := named
    cases named
    have tail := derived (.node "infix_tail" [op, b]) (List.mem_cons_of_mem _ List.mem_cons_self)
      (show "infix_tail" ∈ exprNames by decide)
    have here : RootTypes.Derived op := (tail.kid List.mem_cons_self).self
    cases checked : o.isChecked with
    | true =>
      simp only [SiteTypes.expr, instanceOf?, Tree.kids, spelled, checked, Bool.not_true, Bool.false_eq_true,
        ite_false] at typed
      obtain ⟨us, same, typed⟩ := Option.bind_eq_some_iff.1 typed
      obtain ⟨z, gives, typed⟩ := Option.bind_eq_some_iff.1 typed
      cases typed
      have same := same.symm.trans read
      cases same
      unfold opRowType at gives
      rw [spelled] at gives
      dsimp only at gives
      rw [select_checked _ checked, selected] at gives
      cases gives
      rfl
    | false =>
      obtain ⟨q, l, which, rfl⟩ := infix_operator tail.self
      rcases which with rfl | rfl
      · have typed : atomTyWith d.base.field env a = some ty := by
          simpa [SiteTypes.expr, instanceOf?, Tree.kids, Tree.prod, spelled, checked, exprTyWith] using typed
        rw [List.mapM_cons] at read
        obtain ⟨t, first, read⟩ := Option.bind_eq_some_iff.1 read
        obtain ⟨ts, more, read⟩ := Option.bind_eq_some_iff.1 read
        cases read
        rw [List.mapM_cons] at more
        obtain ⟨u, _, more⟩ := Option.bind_eq_some_iff.1 more
        obtain ⟨none_, nil, more⟩ := Option.bind_eq_some_iff.1 more
        cases more
        rw [List.mapM_nil] at nil
        cases nil
        rw [typed] at first
        rw [owned_of first]
        unfold QuotientProof.silent at loud
        rw [checked] at loud
        cases rt with
        | int w s => rw [first_type selected]
        | _ => cases loud
      · exact (truth_silent List.mem_cons_self (spelled_word (ws := ["==", "!=", "<", "<=", ">", ">="])
          (by decide +kernel) here) spelled selected loud).elim
  · next word rest hk =>
    have hk : ks = [.node "truth_apply" (word :: rest)] := hk
    subst hk
    cases applied
    rcases key with ⟨ck, bad⟩ | key
    · simp at bad
    rw [key] at spelled
    have spelled : OpFamily.ofSpelling? (String.join (word.tokens.map (·.text))) = some (.op o) := spelled
    have node := derived (.node "truth_apply" (word :: rest)) List.mem_cons_self
      (show "truth_apply" ∈ exprNames by decide)
    have here : RootTypes.Derived word := (node.kid List.mem_cons_self).self
    obtain ⟨l, rfl⟩ := truth_operator node.self
    exact (truth_silent (List.mem_cons_of_mem _ List.mem_cons_self)
      (spelled_word (ws := ["band", "bor", "bxor", "bnot"]) (by decide +kernel) here) spelled selected loud).elim
  · next ck hk =>
    have hk : ks = [.node "call" ck] := hk
    subst hk
    split at applied
    · next name target =>
      cases applied
      have back := keys ck name rfl target
      rw [back] at spelled named
      dsimp only at spelled named
      have _filled : name ≠ "array_filled" := by
        intro is
        rw [is, spelled_arrayFilled] at spelled
        cases spelled
      have own : secondCaseDeclared src name = none := by
        have at_ := target
        unfold resolveCall at at_
        split at at_
        · exact undeclared _ _ at_ _ spelled
        · cases at_
      rw [mapM_over] at read
      simp only [SiteTypes.expr, instanceOf?, Tree.kids, target, ite_self, exprTyWith, own] at typed
      split at typed
      · next us ts written arguments =>
        have written : (callArgs ck).mapM (fun x => (atomTyWith d.base.field env x.2).bind MT.ownedTy?) = some us := written
        rw [read] at written
        cases written
        cases named_types named arguments
        unfold opRowType at typed
        rw [spelled] at typed
        dsimp only at typed
        rw [selected] at typed
        cases typed
        rfl
      · cases typed
    · cases applied
  · cases applied

#print axioms first_type
#print axioms applied_result

end Kernel.SiteResults
