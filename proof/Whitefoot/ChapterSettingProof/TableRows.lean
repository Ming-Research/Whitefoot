module

public import Whitefoot.OpProof.AccumulateOperands
public import Whitefoot.OpProof.FactsExact
public import Whitefoot.StateProof.Bounds.Lin
public import Whitefoot.StateSource

/-!
# What a row of the operation table says of a relation

A setting that applies the operation table's value rows (`tableRow`), reads a
comparison, truth or query row by its name and publishes the exact rows' facts
(`exactRowFacts`) owes `StateLaws` that each says of its operands what the table
computes [OP-17]. These lemmas are over any such setting: a comparison's operands
are of one type and a query's hold values of the types their terms have, which
the two laws ask.
-/

@[expose] public section


namespace Kernel
namespace TableRows

/-- A row of the table applied to values, named as a state names it. -/
def tableRow (r : String) (ws : List Owned) : Option Owned :=
  (tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption

theorem tableRow_some {r : String} {o : Op} {ws : List Owned} {z : Owned} (key : rowKeyParts r = (r, []))
    (spelled : OpFamily.ofSpelling? r = some (.op o)) (h : tableRow r ws = some z) : o.apply [] ws = some z := by
  unfold tableRow at h
  rw [key] at h
  dsimp only at h
  cases eq : tableOperation r [] ws with
  | error e =>
    rw [eq] at h
    cases h
  | ok w =>
    rw [eq] at h
    cases h
    exact (tableOperation_ok spelled).1 eq

theorem eval_some {row : ScalarRow} {o : Op} {targs : List Ty} {ws : List Owned} {z : Owned}
    (h : row.eval o targs ws = some z) : ∃ d, row.decode o targs ws = some d ∧ z = row.value o d := by
  unfold ScalarRow.eval at h
  split at h
  · rename_i d hd
    split at h
    · cases h
      exact ⟨d, hd, rfl⟩
    · cases h
  · cases h

/-- The operands and the result of a row of two integers of one type. -/
theorem int2_row {o : Op} {row : ScalarRow} (rows : o.rows = [row]) {read : row.In → IntTy × Int × Int}
    (decode : ∀ ws d, row.decode o [] ws = some d → int2? ws = some (read d)) {ws : List Owned} {z : Owned}
    (h : o.apply [] ws = some z) :
    ∃ d, ws = [(read d).1.val (read d).2.1, (read d).1.val (read d).2.2] ∧ z = row.value o d := by
  rw [Op.apply_single rows] at h
  obtain ⟨d, hd, hz⟩ := eval_some h
  exact ⟨d, (int2?_some (t := (read d).1) (x := (read d).2.1) (y := (read d).2.2) (decode ws d hd)).1, hz⟩

/-- Where the table gives a value, it is its family's at the written types. -/
theorem tableOperation_at {q : String} {tys : List String} {ws : List Owned} {z : Owned}
    (h : (tableOperation q tys ws).toOption = some z) :
    ∃ o ts, OpFamily.ofSpelling? q = some (.op o) ∧ tys.mapM numTyNamed? = some ts ∧ o.apply ts ws = some z := by
  unfold tableOperation at h
  split at h
  · rename_i o spelled
    split at h
    · cases h
    · rename_i ts named
      refine ⟨o, ts, spelled, named, ?_⟩
      cases applied : o.apply ts ws with
      | some v =>
        rw [applied] at h
        cases h
        rfl
      | none =>
        rw [applied] at h
        cases domain : o.domainAt ts ws with
        | none =>
          rw [domain] at h
          cases h
        | some b =>
          rw [domain] at h
          cases b <;> cases h
  · cases h
  · cases h

/-- A relation's row at operands read at their values' types gives the table's
value. -/
theorem value_row {q : String} {o : Op} {ts us : List Ty} {ws : List Owned} {z : Owned}
    (spelled : OpFamily.ofSpelling? q = some (.op o)) (ap : o.apply ts ws = some z) (len : us.length = ws.length)
    (hws : (us.zip (ws.map Val.ofOwned)).mapM (fun (p : Ty × Val) => valAt p.1 p.2) = some ws) :
    opRowValue q ts us (ws.map Val.ofOwned) = some (Val.ofOwned z) := by
  unfold opRowValue
  rw [spelled]
  dsimp only
  rw [ite_eq_left (by simp [len])]
  split
  · rename_i os hos
    have same : os = ws := Option.some.inj (hos.symm.trans hws)
    rw [same, ap]
    rfl
  · rename_i none_
    cases none_.symm.trans hws

/-! ## Comparisons -/

theorem int_or_other (w : Owned) : (∃ b s z, w = .int b s z) ∨ Val.ofOwned w = .other w := by
  cases w <;> first
    | exact .inl ⟨_, _, _, rfl⟩
    | exact .inr rfl

section Relations

variable {σ : RelSetting} {f : RelFrame σ} {a b : Term} {x y : Owned}

theorem cmp_int {op : Cmp} {m n : Int} (ha : evalVal σ f a = some (.int m)) (hb : evalVal σ f b = some (.int n)) :
    evalRel σ f (.cmp op a b) = some (op.eval m n) := by
  simp only [evalRel, ha, hb]

/-- `==` and `!=` of two operands of one type, which are integers of one width
and signedness or neither one [OP-16]. -/
theorem cmp_equality (alike : ∀ w s, (∃ m, x = .int w s m) ↔ ∃ n, y = .int w s n)
    (ha : evalVal σ f a = some (Val.ofOwned x)) (hb : evalVal σ f b = some (Val.ofOwned y)) :
    evalRel σ f (.cmp .eq a b) = some (eqValue x y) ∧ evalRel σ f (.cmp .ne a b) = some (neqValue x y) := by
  rcases int_or_other x with ⟨w, s, m, rfl⟩ | hx
  · obtain ⟨n, rfl⟩ := (alike w s).1 ⟨m, rfl⟩
    have he := cmp_int (op := .eq) ha hb
    have hn := cmp_int (op := .ne) ha hb
    rw [he, hn]
    by_cases same : m = n <;> simp [Cmp.eval, eqValue, neqValue, same]
  · rcases int_or_other y with ⟨w, s, n, rfl⟩ | hy
    · obtain ⟨m, rfl⟩ := (alike w s).2 ⟨n, rfl⟩
      cases hx
    · rw [hx] at ha
      rw [hy] at hb
      constructor <;> simp only [evalRel, ha, hb, Owned.valueEq, neqValue]

/-- A comparison row's name is its spelling alone. -/
theorem cmp_key {r : String} {op : Cmp} (h : cmpOfRow r = some op) :
    rowKeyParts r = (r, []) ∧ r ≠ "std::process::exit_status" ∧ r ≠ "array_filled" := by
  unfold cmpOfRow at h
  split at h <;> first
    | (cases h; done)
    | decide +kernel

/-- A comparison row of two operands of one type gives the truth of the
comparison. -/
theorem cmp_row {r : String} {op : Cmp} {z : Owned} (h : cmpOfRow r = some op) (app : tableRow r [x, y] = some z)
    (alike : ∀ w s, (∃ m, x = .int w s m) ↔ ∃ n, y = .int w s n)
    (ha : evalVal σ f a = some (Val.ofOwned x)) (hb : evalVal σ f b = some (Val.ofOwned y)) :
    ∃ t, evalRel σ f (.cmp op a b) = some t ∧ z = Owned.bool t := by
  have key := (cmp_key h).1
  have order : ∀ o : Op, Op.rows o = [rowOrder] → o.apply [] [x, y] = some z →
      ∃ (t : IntTy) (m n : Int), x = t.val m ∧ y = t.val n ∧ z = rowOrder.value o ((t, m, n) : IntTy × Int × Int) := by
    intro o rows ap
    obtain ⟨d, hw, hz⟩ := int2_row rows (read := fun d => d) (fun _ _ hd => hd) ap
    simp only [List.cons.injEq, and_true] at hw
    exact ⟨d.1, d.2.1, d.2.2, hw.1, hw.2, hz⟩
  unfold cmpOfRow at h
  split at h
  · cases h
    have ap := tableRow_some (o := .eq) key (by decide +kernel) app
    rw [Op.apply_single (row := rowEq) rfl] at ap
    obtain ⟨d, hd, rfl⟩ := eval_some ap
    cases hd
    exact ⟨_, (cmp_equality alike ha hb).1, rfl⟩
  · cases h
    have ap := tableRow_some (o := .ne) key (by decide +kernel) app
    rw [Op.apply_single (row := rowEq) rfl] at ap
    obtain ⟨d, hd, rfl⟩ := eval_some ap
    cases hd
    exact ⟨_, (cmp_equality alike ha hb).2, rfl⟩
  · cases h
    obtain ⟨t, m, n, rfl, rfl, rfl⟩ := order .lt rfl (tableRow_some (o := .lt) key (by decide +kernel) app)
    exact ⟨_, cmp_int (op := .lt) ha hb, rfl⟩
  · cases h
    obtain ⟨t, m, n, rfl, rfl, rfl⟩ := order .le rfl (tableRow_some (o := .le) key (by decide +kernel) app)
    exact ⟨_, cmp_int (op := .le) ha hb, rfl⟩
  · cases h
    obtain ⟨t, m, n, rfl, rfl, rfl⟩ := order .gt rfl (tableRow_some (o := .gt) key (by decide +kernel) app)
    exact ⟨_, cmp_int (op := .gt) ha hb, rfl⟩
  · cases h
    obtain ⟨t, m, n, rfl, rfl, rfl⟩ := order .ge rfl (tableRow_some (o := .ge) key (by decide +kernel) app)
    exact ⟨_, cmp_int (op := .ge) ha hb, rfl⟩
  · cases h

end Relations

/-! ## Truth rows -/

theorem boolOf_some {w : Owned} {t : Bool} (h : boolOf? w = some t) : w = Owned.bool t := by
  unfold boolOf? at h
  split at h <;> cases h <;> rfl

theorem truth_key {r : String} {k : TruthRow} (h : truthOfRow r = some k) :
    rowKeyParts r = (r, []) ∧ r ≠ "std::process::exit_status" ∧ r ≠ "array_filled" := by
  unfold truthOfRow at h
  split at h <;> first
    | (cases h; done)
    | decide +kernel

theorem bool2_decode {o : Op} {ws : List Owned} {d : Bool × Bool} (h : rowBool2.decode o [] ws = some d) :
    ws = [Owned.bool d.1, Owned.bool d.2] := by
  match ws, h with
  | [], h =>
    change (none : Option (Bool × Bool)) = some d at h
    cases h
  | [_], h =>
    change (none : Option (Bool × Bool)) = some d at h
    cases h
  | _ :: _ :: _ :: _, h =>
    change (none : Option (Bool × Bool)) = some d at h
    cases h
  | [a, b], h =>
    replace h : (match (generalizing := false) boolOf? a, boolOf? b with
      | some x, some y => some (x, y)
      | _, _ => none) = some d := h
    cases ea : boolOf? a with
    | none =>
      rw [ea] at h
      cases h
    | some x =>
      cases eb : boolOf? b with
      | none =>
        rw [ea, eb] at h
        cases h
      | some y =>
        rw [ea, eb] at h
        cases h
        rw [boolOf_some ea, boolOf_some eb]

theorem bnot_decode {o : Op} {ws : List Owned} {d : Bool} (h : rowBnot.decode o [] ws = some d) :
    ws = [Owned.bool d] := by
  match ws, h with
  | [], h =>
    change (none : Option Bool) = some d at h
    cases h
  | _ :: _ :: _, h =>
    change (none : Option Bool) = some d at h
    cases h
  | [a], h =>
    replace h : boolOf? a = some d := h
    rw [boolOf_some h]

/-- A truth row takes truth values and gives the truth its row states of them. -/
theorem truth_row {r : String} {k : TruthRow} {ws : List Owned} {z : Owned} (h : truthOfRow r = some k)
    (app : tableRow r ws = some z) :
    ∃ bs t, ws = bs.map Owned.bool ∧ k.apply bs = some t ∧ z = Owned.bool t := by
  have key := (truth_key h).1
  have two : ∀ o : Op, Op.rows o = [rowBool2] → o.apply [] ws = some z →
      ∃ x y : Bool, ws = [Owned.bool x, Owned.bool y] ∧ z = rowBool2.value o ((x, y) : Bool × Bool) := by
    intro o rows ap
    rw [Op.apply_single rows] at ap
    obtain ⟨d, hd, hz⟩ := eval_some ap
    exact ⟨d.1, d.2, bool2_decode hd, hz⟩
  unfold truthOfRow at h
  split at h
  · cases h
    obtain ⟨x, y, rfl, rfl⟩ := two .band rfl (tableRow_some (o := .band) key (by decide +kernel) app)
    exact ⟨[x, y], _, rfl, rfl, rfl⟩
  · cases h
    obtain ⟨x, y, rfl, rfl⟩ := two .bor rfl (tableRow_some (o := .bor) key (by decide +kernel) app)
    exact ⟨[x, y], _, rfl, rfl, rfl⟩
  · cases h
    obtain ⟨x, y, rfl, rfl⟩ := two .bxor rfl (tableRow_some (o := .bxor) key (by decide +kernel) app)
    exact ⟨[x, y], _, rfl, rfl, rfl⟩
  · cases h
    have ap := tableRow_some (o := .bnot) key (by decide +kernel) app
    rw [Op.apply_single (row := rowBnot) rfl] at ap
    obtain ⟨d, hd, rfl⟩ := eval_some ap
    exact ⟨[d], _, bnot_decode hd, rfl, rfl⟩
  · cases h

/-! ## Domain queries -/

theorem query_key (o : Op) :
    o.isQuery = true → rowKeyParts (OpFamily.op o).spelling = ((OpFamily.op o).spelling, []) ∧
      (OpFamily.op o).spelling ≠ "std::process::exit_status" ∧ (OpFamily.op o).spelling ≠ "array_filled" := by
  cases o <;> decide +kernel

/-- A query row's name is a query family's spelling alone. -/
theorem query_named {r : String} (h : opRowQuery r = true) : ∃ o, OpFamily.ofSpelling? r = some (.op o) ∧
    o.isQuery = true ∧ rowKeyParts r = (r, []) ∧ r ≠ "std::process::exit_status" ∧ r ≠ "array_filled" := by
  unfold opRowQuery at h
  split at h
  · rename_i o ho
    have found : (OpFamily.op o).spelling = r := by simpa using List.find?_some ho
    have key := query_key o h
    rw [found] at key
    exact ⟨o, ho, h, key⟩
  · cases h

/-- A query row gives a truth value. -/
theorem query_bool {o : Op} (query : o.isQuery = true) {ws : List Owned} {z : Owned} (h : o.apply [] ws = some z) :
    ∃ t, z = Owned.bool t := by
  have shape : ∃ row : ScalarRow, o.rows = [row] ∧ ∀ d, ∃ t, row.value o d = Owned.bool t := by
    cases o <;> first
      | exact absurd query (by decide)
      | exact ⟨rowDefined2, rfl, fun _ => ⟨_, rfl⟩⟩
      | exact ⟨rowDefined1, rfl, fun _ => ⟨_, rfl⟩⟩
      | exact ⟨rowDefinedShift, rfl, fun _ => ⟨_, rfl⟩⟩
      | exact ⟨rowCvtDefined, rfl, fun _ => ⟨_, rfl⟩⟩
  obtain ⟨row, rows, truth⟩ := shape
  rw [Op.apply_single rows] at h
  obtain ⟨d, _, rfl⟩ := eval_some h
  exact truth d

section Queries

variable {σ : StateSetting} {own : σ.Ty → Option Ty} {f : RelFrame σ.toRelSetting}

/-- The operands of a row in a relation, read at the types their terms have, are
the values the row was applied to. -/
theorem operands_read (reads : ∀ t w, ReadTyped σ f t w →
      ∃ ty u, typeOf σ.toRelSetting f.tyOf t = some ty ∧ own ty = some u ∧ valAt u (Val.ofOwned w) = some w) :
    ∀ (args : Terms) (ws : List Owned), evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned) →
      (∀ p ∈ args.toList.zip ws, ReadTyped σ f p.1 p.2) →
      ∃ ats us, typesOf σ.toRelSetting f.tyOf args = some ats ∧ ats.mapM own = some us ∧ us.length = ws.length ∧
        (us.zip (ws.map Val.ofOwned)).mapM (fun (p : Ty × Val) => valAt p.1 p.2) = some ws
  | .nil, ws, h, _ => by
    simp only [evalVals, Option.some.injEq] at h
    cases ws with
    | nil => exact ⟨[], [], by simp only [typesOf], rfl, rfl, rfl⟩
    | cons w ws => cases h
  | .cons t rest, ws, h, typed => by
    simp only [evalVals] at h
    split at h
    · rename_i v vs hv hvs
      cases ws with
      | nil => cases h
      | cons w ws =>
        simp only [List.map_cons, Option.some.injEq, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ty, u, hty, hu, hw⟩ := reads t w (typed (t, w) (by simp [Terms.toList]))
        obtain ⟨ats, us, hats, hus, len, hws⟩ := operands_read reads rest ws hvs fun p hp =>
          typed p (by simp [Terms.toList, hp])
        refine ⟨ty :: ats, u :: us, by simp only [typesOf, hty, hats], ?_, by simp [len], ?_⟩
        · simp [List.mapM_cons, hu, hus]
        · simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, hw, hws]
          rfl
    · cases h

/-- A query in a relation, its operands read at values of their types, gives the
truth value the row gives of them. -/
theorem query_row (value : ∀ r ats vs, σ.rowValue r [] ats vs = (ats.mapM own).bind fun us => opRowValue r [] us vs)
    (reads : ∀ t w, ReadTyped σ f t w →
      ∃ ty u, typeOf σ.toRelSetting f.tyOf t = some ty ∧ own ty = some u ∧ valAt u (Val.ofOwned w) = some w)
    {r : String} {ws : List Owned} {z : Owned} {args : Terms} (query : σ.rowQuery r = true) (named : opRowQuery r = true)
    (app : tableRow r ws = some z) (vals : evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned))
    (typed : ∀ p ∈ args.toList.zip ws, ReadTyped σ f p.1 p.2) :
    ∃ t, evalRel σ.toRelSetting f (.bare (.row r [] args)) = some t ∧ z = Owned.bool t := by
  obtain ⟨o, spelled, isQuery, key, _⟩ := query_named named
  have ap := tableRow_some key spelled app
  obtain ⟨t, rfl⟩ := query_bool isQuery ap
  obtain ⟨ats, us, hats, hus, len, hws⟩ := operands_read reads args ws vals typed
  have row : σ.rowValue r [] ats (ws.map Val.ofOwned) = some (.other (Owned.bool t)) := by
    rw [value, hus]
    show opRowValue r [] us (ws.map Val.ofOwned) = _
    unfold opRowValue
    rw [spelled]
    dsimp only
    rw [ite_eq_left (by simp [len])]
    split
    · rename_i os hos
      have same : os = ws := Option.some.inj (hos.symm.trans hws)
      subst same
      rw [ap]
      cases t <;> rfl
    · rename_i none_
      cases none_.symm.trans hws
  have answer : evalQuery σ.toRelSetting f r [] args = some t := by
    unfold evalQuery
    rw [hats, vals]
    dsimp only
    rw [row]
    show Owned.bool? (Owned.bool t) = some t
    cases t <;> decide +kernel
  have none_ : ([] : List String).mapM σ.toRelSetting.named = some [] := rfl
  refine ⟨t, ?_, rfl⟩
  simp only [evalRel, none_, query, ↓reduceIte]
  exact answer

end Queries

/-! ## The exact rows' facts -/

theorem exactRowFacts_spec {r : String} {args : List Term} {res : Term} {rel : Rel}
    (mem : rel ∈ exactRowFacts r args res) :
    (r = "+" ∧ ∃ a b, args = [a, b] ∧ rel = .cmp .eq res (.add a b)) ∨
      (r = "-" ∧ ∃ a b, args = [a, b] ∧ rel = .cmp .eq res (.sub a b)) ∨
      (r = "*" ∧ ∃ w s c x, (args = [.lit w s c, x] ∨ args = [x, .lit w s c]) ∧
        rel = .cmp .eq res (.mul (.lit w s c) x)) := by
  unfold exactRowFacts at mem
  split at mem <;> first
    | (cases mem; done)
    | (cases List.mem_singleton.1 mem
       first
         | exact .inl ⟨rfl, _, _, rfl, rfl⟩
         | exact .inr (.inl ⟨rfl, _, _, rfl, rfl⟩)
         | exact .inr (.inr ⟨rfl, _, _, _, _, .inl rfl, rfl⟩)
         | exact .inr (.inr ⟨rfl, _, _, _, _, .inr rfl, rfl⟩))

theorem two_values {g : Term → Option Val} {a b : Term} {ws : List Owned}
    (h : [a, b].mapM g = some (ws.map Val.ofOwned)) :
    ∃ x y, ws = [x, y] ∧ g a = some (Val.ofOwned x) ∧ g b = some (Val.ofOwned y) := by
  cases ga : g a with
  | none => simp [List.mapM_cons, ga] at h
  | some u =>
    cases gb : g b with
    | none => simp [List.mapM_cons, ga, gb] at h
    | some v =>
      have h' : some [u, v] = some (ws.map Val.ofOwned) := by
        rw [← h]
        simp [List.mapM_cons, ga, gb]
      rcases ws with _ | ⟨x, _ | ⟨y, _ | ⟨w, rest⟩⟩⟩
      · cases h'
      · cases h'
      · simp only [List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at h'
        exact ⟨x, y, rfl, by rw [h'.1], by rw [h'.2]⟩
      · simp at h'

/-- The facts the exact rows publish hold of the result the table gives. -/
theorem exact_facts {σ : RelSetting} {f : RelFrame σ} {r : String} {args : List Term} {res : Term} {ws : List Owned}
    {z : Owned} (app : tableRow r ws = some z)
    (vals : args.mapM (fun t => evalVal σ f t) = some (ws.map Val.ofOwned))
    (hr : evalVal σ f res = some (Val.ofOwned z)) :
    ∀ rel ∈ exactRowFacts r args res, evalRel σ f rel = some true := by
  intro rel mem
  have exact_ : ∀ {o : Op} {row : ScalarRow} (_ : o.rows = [row]) (read : row.In → IntTy × Int × Int)
      (_ : ∀ ws d, row.decode o [] ws = some d → int2? ws = some (read d))
      (_ : ∀ d, row.value o d = (read d).1.val (exactValue o (read d).2.1 (read d).2.2)) {a b : Term},
      o.apply [] ws = some z → [a, b].mapM (fun t => evalVal σ f t) = some (ws.map Val.ofOwned) →
      ∃ m n, evalVal σ f a = some (.int m) ∧ evalVal σ f b = some (.int n) ∧
        evalVal σ f res = some (.int (exactValue o m n)) := by
    intro o row rows read decode value a b ap two
    obtain ⟨d, hw, hz⟩ := int2_row rows decode ap
    obtain ⟨x, y, rfl, ha, hb⟩ := two_values two
    simp only [List.cons.injEq, and_true] at hw
    rw [hw.1] at ha
    rw [hw.2] at hb
    rw [hz, value] at hr
    exact ⟨_, _, ha, hb, hr⟩
  have cmp : ∀ {t : Term} {m : Int}, evalVal σ f res = some (.int m) → evalVal σ f t = some (.int m) →
      evalRel σ f (.cmp .eq res t) = some true := by
    intro t m h1 h2
    rw [cmp_int h1 h2]
    simp [Cmp.eval]
  rcases exactRowFacts_spec mem with ⟨rfl, a, b, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl⟩ | ⟨rfl, w, s, c, x, args_, rfl⟩
  · obtain ⟨m, n, ha, hb, hz⟩ := exact_ (o := .add) (row := rowAdd) rfl (fun d => d) (fun _ _ hd => hd) (fun _ => rfl)
      (tableRow_some (by decide +kernel) (by decide +kernel) app) vals
    exact cmp hz (by simp only [evalVal, ha, hb, Option.bind_some, Val.asInt, exactValue])
  · obtain ⟨m, n, ha, hb, hz⟩ := exact_ (o := .sub) (row := rowSub) rfl (fun d => d) (fun _ _ hd => hd) (fun _ => rfl)
      (tableRow_some (by decide +kernel) (by decide +kernel) app) vals
    exact cmp hz (by simp only [evalVal, ha, hb, Option.bind_some, Val.asInt, exactValue])
  · have ap := tableRow_some (o := .mul) (by decide +kernel) (by decide +kernel) app
    rcases args_ with rfl | rfl
    · obtain ⟨m, n, ha, hb, hz⟩ := exact_ (o := .mul) (row := rowMul) rfl (fun d => d) (fun _ _ hd => hd)
        (fun _ => rfl) ap vals
      refine cmp hz ?_
      rw [evalVal, ha, hb]
      rfl
    · obtain ⟨m, n, ha, hb, hz⟩ := exact_ (o := .mul) (row := rowMul) rfl (fun d => d) (fun _ _ hd => hd)
        (fun _ => rfl) ap vals
      refine cmp hz ?_
      rw [evalVal, ha, hb]
      show some (Val.int (n * m)) = some (Val.int (m * n))
      rw [Int.mul_comm]

/-- They name only the operands and the result. -/
theorem exact_names (r : String) (args : List Term) (res : Term) : ∀ rel ∈ exactRowFacts r args res,
    ∀ x ∈ rel.names, x ∈ args.flatMap Term.names ∨ x ∈ res.names := by
  intro rel mem x hx
  have flat : ∀ {a b : Term}, x ∈ a.names ∨ x ∈ b.names → x ∈ [a, b].flatMap Term.names := by
    intro a b h
    simpa using h
  rcases exactRowFacts_spec mem with ⟨_, a, b, rfl, rfl⟩ | ⟨_, a, b, rfl, rfl⟩ | ⟨_, w, s, c, y, args_, rfl⟩
  · exact (StateProof.Bounds.names_cmp.1 hx).symm.imp_left fun h => flat (StateProof.Bounds.names_two.1.1 h)
  · exact (StateProof.Bounds.names_cmp.1 hx).symm.imp_left fun h => flat (StateProof.Bounds.names_two.2.1.1 h)
  · refine (StateProof.Bounds.names_cmp.1 hx).symm.imp_left fun h => ?_
    have h' := StateProof.Bounds.names_two.2.2.1 h
    rcases args_ with rfl | rfl
    · exact flat h'
    · exact flat h'.symm

/-- They read no more than the operands and the result do. -/
theorem exact_stable (r : String) (args : List Term) (res : Term) (stable : args.all Term.stable = true)
    (result : res.stable = true) : ∀ rel ∈ exactRowFacts r args res, rel.stable = true := by
  intro rel mem
  rcases exactRowFacts_spec mem with ⟨_, a, b, rfl, rfl⟩ | ⟨_, a, b, rfl, rfl⟩ | ⟨_, w, s, c, y, rfl | rfl, rfl⟩ <;>
    simp_all [Rel.stable, Term.stable]

/-- The multiplication's operands stand in either order. -/
theorem commutes {r : String} (x y : Owned) (h : exactRowCommutes r = true) : tableRow r [y, x] = tableRow r [x, y] := by
  have eq : r = "*" := by simpa [exactRowCommutes] using h
  subst eq
  exact FactsExact.tableOperation_mul_comm _ x y

end TableRows
end Kernel
