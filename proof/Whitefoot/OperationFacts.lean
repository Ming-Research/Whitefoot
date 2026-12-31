module

public import Whitefoot.QuotientClause
public import Whitefoot.OpProof.Compose
public import Whitefoot.StateProof.DomainAtom

/-! # The table's facts, read at a site [OP-17]

The operation table proves its facts in the frame of one application,
over the names r, a and b. A site publishes them over its own terms.
The terms of a fact are literals, those names, the affine operations and
the rows `*`, `/` and `ishl`, so equal types and equal values of the names
give equal values of every relation. -/

@[expose] public section


namespace Kernel.QuotientProof

variable {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts} {env : FactEnv}
    {a b x y : Term}

/-- Compare a site's symbolic operand with the corresponding term of
the table application. Preserve absence as well as successful lookup. -/
structure OperandAt (fr : RelFrame (siteRelSetting src)) (lay : Layouts) (env : FactEnv)
    (a x : Term) : Prop where
  type : typeOf (siteRelSetting src) fr.tyOf a =
    (typeOf (factSetting (Inventory.of []) [] lay)
      (factFrame (Inventory.of []) [] lay env).tyOf x).map MT.owned
  value : evalVal (siteRelSetting src) fr a =
    evalVal _ (factFrame (Inventory.of []) [] lay env) x

private theorem binary_value (op : String) (left : OperandAt fr lay env a x)
    (right : OperandAt fr lay env b y) :
    evalVal _ fr (.row op [] (.cons a (.cons b .nil))) =
      evalVal _ (factFrame (Inventory.of []) [] lay env) (.row op [] (.cons x (.cons y .nil))) := by
  simp only [evalVal, typesOf, evalVals, left.type, right.type, left.value, right.value]
  let table := factFrame (Inventory.of []) [] lay env
  cases typeOf (factSetting (Inventory.of []) [] lay) table.tyOf x <;>
    cases typeOf (factSetting (Inventory.of []) [] lay) table.tyOf y <;>
    first | rfl | cases evalVal _ table x <;> cases evalVal _ table y <;> rfl

theorem quotient_value (left : OperandAt fr lay env a x) (right : OperandAt fr lay env b y) :
    evalVal _ fr (quotient a b) =
      evalVal _ (factFrame (Inventory.of []) [] lay env) (quotient x y) :=
  binary_value "/" left right

/-- The rows the table's facts name take numeric types only. Their result
type does not depend on the program's declarations. -/
private theorem row_type (inv : Inventory) {op : String} (known : op = "*" ∨ op = "/" ∨ op = "ishl")
    (tys : List Ty) : opRowType inv [] op [] tys = opRowType (Inventory.of []) [] op [] tys := by
  rcases known with rfl | rfl | rfl
  · simp only [opRowType, FactsExact.spell_mul, Op.select?, rows_mul]
    <;> rfl
  · simp only [opRowType, FactsExact.spell_div, Op.select?, rows_div]
    <;> rfl
  · simp only [opRowType, FactsExact.spell_ishl, Op.select?, rows_ishl]
    <;> rfl

private theorem binary_operand {op : String} (known : op = "*" ∨ op = "/" ∨ op = "ishl")
    (left : OperandAt fr lay env a x) (right : OperandAt fr lay env b y) :
    OperandAt fr lay env (.row op [] (.cons a (.cons b .nil))) (.row op [] (.cons x (.cons y .nil))) := by
  refine ⟨?_, binary_value op left right⟩
  simp only [typeOf, typesOf, left.type, right.type]
  cases typeOf (factSetting (Inventory.of []) [] lay)
      (factFrame (Inventory.of []) [] lay env).tyOf x with
  | none => rfl
  | some t =>
    cases typeOf (factSetting (Inventory.of []) [] lay)
        (factFrame (Inventory.of []) [] lay env).tyOf y with
    | none => rfl
    | some u => exact congrArg (Option.map MT.owned) (row_type (siteInput src).inv known [t, u])

theorem power_operand (t : IntTy) (right : OperandAt fr lay env b y) :
    OperandAt fr lay env (power t b) (power t y) :=
  binary_operand (.inr (.inr rfl)) ⟨rfl, rfl⟩ right

#print axioms power_operand
#print axioms quotient_value

/-- Local evidence for the exact occurrence after interval refinement.
Its arguments and result are those used by the scalar table. -/
structure Application (op : Op) (row : ScalarRow) (ctx : FactCtx) (vs : List Owned)
    (rt : Ty) (z : Owned) : Prop where
  selected : op.select? (Inventory.of []) [] ctx.targs ctx.tys = some (row, rt)
  admitted : ctx.Admits vs
  typed : OperandsTyped (Inventory.of []) ctx.tys vs
  evaluated : row.eval op ctx.targs vs = some z

theorem Application.holds {op : Op} {row : ScalarRow} {ctx : FactCtx} {vs : List Owned}
    {rt : Ty} {z : Owned} (run : Application op row ctx vs rt z) (lay : Layouts)
    {fact : ResultFact} (mem : fact ∈ row.stepFacts op ctx) :
    fact.Holds (Inventory.of []) [] lay (appEnv ctx.tys vs rt z) :=
  resultFactsSound _ _ _ _ _ _ lay ctx _ _ run.selected rfl rfl run.admitted run.typed run.evaluated fact mem

end Kernel.QuotientProof

namespace Kernel.OperationFacts

open QuotientProof

/-! ## The terms, relations and facts of the table -/

inductive Operand (ns : List String) : Term → Prop where
  | literal (w : Nat) (s : Bool) (z : Int) : Operand ns (.lit w s z)
  | named {x : String} : x ∈ ns → Operand ns (.name x)
  | add {a b : Term} : Operand ns a → Operand ns b → Operand ns (.add a b)
  | sub {a b : Term} : Operand ns a → Operand ns b → Operand ns (.sub a b)
  | mul {a b : Term} : Operand ns a → Operand ns b → Operand ns (.mul a b)
  | row {op : String} {a b : Term} : op = "*" ∨ op = "/" ∨ op = "ishl" → Operand ns a → Operand ns b →
      Operand ns (.row op [] (.cons a (.cons b .nil)))

inductive Relation (ns : List String) : Rel → Prop where
  | compare (op : Cmp) {a b : Term} : Operand ns a → Operand ns b → Relation ns (.cmp op a b)
  | both {p q : Rel} : Relation ns p → Relation ns q → Relation ns (.truth2 .band p q)
  | defined (q : String) {a b : Term} : Operand ns a → Operand ns b → Relation ns (.defined q a b)

/-- A fact with no parameter. -/
inductive Plain (ns : List String) : ResultFact → Prop where
  | plain {p : Rel} : Relation ns p → Plain ns (.plain p)
  | whenC (c : Bool) {f : ResultFact} : Plain ns f → Plain ns (.whenC c f)
  | whenG {g : Rel} {f : ResultFact} : Relation ns g → Plain ns f → Plain ns (.whenG g f)

/-- The one family of the table never stands under a guard. -/
inductive Body (ns : List String) : ResultFact → Prop where
  | simple {f : ResultFact} : Plain ns f → Body ns f
  | family {x y q : Term} : Operand ns x → Operand ns y → Operand ns q →
      Body ns (.family (divisionAt x y q))

inductive Shape (ns : List String) : ResultFact → Prop where
  | body {f : ResultFact} : Body ns f → Shape ns f
  | payload {f : ResultFact} : Body ns f → Shape ns (.onOk f)

/-- Facts under a further substitution, as the remainder and the right
shift use the facts of a quotient. -/
theorem Operand.subst {ns ms : List String} {m : List (String × Term)}
    (names : ∀ x ∈ ns, Operand ms ((Term.name x).substMany m)) {t : Term} (h : Operand ns t) :
    Operand ms (t.substMany m) := by
  induction h with
  | literal w s z => exact .literal w s z
  | named mem => exact names _ mem
  | add _ _ left right => exact .add left right
  | sub _ _ left right => exact .sub left right
  | mul _ _ left right => exact .mul left right
  | row known _ _ left right => exact .row known left right

theorem Relation.subst {ns ms : List String} {m : List (String × Term)}
    (names : ∀ x ∈ ns, Operand ms ((Term.name x).substMany m)) {r : Rel} (h : Relation ns r) :
    Relation ms (r.substMany m) := by
  induction h with
  | compare op left right => exact .compare op (left.subst names) (right.subst names)
  | both _ _ left right => exact .both left right
  | defined q left right => exact .defined q (left.subst names) (right.subst names)

theorem Plain.subst {ns ms : List String} {m : List (String × Term)}
    (names : ∀ x ∈ ns, Operand ms ((Term.name x).substMany m)) {f : ResultFact} (h : Plain ns f) :
    Plain ms (f.substMany m) := by
  induction h with
  | plain r => exact .plain (r.subst names)
  | whenC c _ ih => exact .whenC c ih
  | whenG g _ ih => exact .whenG (g.subst names) ih

theorem Body.subst {ns ms : List String} {m : List (String × Term)}
    (names : ∀ x ∈ ns, Operand ms ((Term.name x).substMany m)) {f : ResultFact} (h : Body ns f) :
    Body ms (f.substMany m) := by
  cases h with
  | simple f => exact .simple (f.subst names)
  | family x y q => exact .family (x.subst names) (y.subst names) (q.subst names)

/-! ## The facts of each row have these forms -/

def Shaped (P : ResultFact → Prop) (fs : List ResultFact) : Prop := ∀ f ∈ fs, P f

namespace Shaped

variable {P Q : ResultFact → Prop} {fs gs : List ResultFact}

theorem nil : Shaped P [] := fun _ h => absurd h List.not_mem_nil

theorem cons {f : ResultFact} (h : P f) (t : Shaped P fs) : Shaped P (f :: fs) :=
  List.forall_mem_cons.mpr ⟨h, t⟩

theorem append (h : Shaped P fs) (t : Shaped P gs) : Shaped P (fs ++ gs) := fun f mem =>
  (List.mem_append.mp mem).elim (h f) (t f)

theorem mono (h : Shaped P fs) (into : ∀ f, P f → Q f) : Shaped Q fs := fun f mem => into f (h f mem)

theorem map {g : ResultFact → ResultFact} (h : Shaped P fs) (into : ∀ f, P f → Q (g f)) :
    Shaped Q (fs.map g) := by
  intro f mem
  obtain ⟨f, old, rfl⟩ := List.mem_map.mp mem
  exact into f (h f old)

theorem at_int {c : FactCtx} {k : IntTy → List ResultFact} (h : ∀ t, Shaped P (k t)) :
    Shaped P (atIntTy c k) := by
  unfold atIntTy
  split
  · exact h _
  · exact nil

end Shaped

abbrev one : List String := ["r", "a"]
abbrev two : List String := ["r", "a", "b"]

private theorem result {ns : List String} (hr : "r" ∈ ns) : Operand ns tR := .named hr
private theorem first {ns : List String} (hr : "a" ∈ ns) : Operand ns (tOpd 0) := .named hr
private theorem second : Operand two (tOpd 1) :=
  .named (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

section Cells

variable {ns : List String}

theorem interval (hr : "r" ∈ ns) (t : IntTy) (lo hi : Int) : Shaped (Plain ns) (itvFacts t lo hi) := by
  unfold itvFacts
  split
  · exact .cons (.plain (.compare _ (.literal ..) (.named hr)))
      (.cons (.plain (.compare _ (.named hr) (.literal ..))) .nil)
  · exact .nil

theorem hull (hr : "r" ∈ ns) (t : IntTy) (h : Option Itv) : Shaped (Plain ns) (hullFacts t h) := by
  cases h with
  | none => exact .nil
  | some i => exact interval hr _ _ _

theorem clamped (hr : "r" ∈ ns) (t : IntTy) (h : Option Itv) : Shaped (Plain ns) (clampFacts t h) := by
  cases h with
  | none => exact .nil
  | some i => exact interval hr _ _ _

theorem conditional (c : Bool) {fs : List ResultFact} (h : Shaped (Plain ns) fs) :
    Shaped (Plain ns) (fs.map (ResultFact.whenC c)) :=
  h.map fun _ => .whenC c

theorem hulls (hr : "r" ∈ ns) (t : IntTy) (c : Bool) (h : Option Itv) :
    Shaped (Plain ns) (hullWhen t c h) :=
  conditional c (hull hr t h)

theorem value (hr : "r" ∈ ns) (v : Owned) : Shaped (Plain ns) (valueFacts v) := by
  unfold valueFacts
  split
  · split
    · split
      · exact interval hr _ _ _
      · exact .nil
    · exact .nil
  · exact .nil

theorem values (hr : "r" ∈ ns) (v : Owned) : Shaped (Shape ns) (resultFacts v) := by
  unfold resultFacts
  split
  · exact (value hr _).map fun _ h => .payload (.simple h)
  · exact (value hr _).mono fun _ h => .body (.simple h)

theorem single (hr : "r" ∈ ns) (row : ScalarRow) (op : Op) (c : FactCtx) :
    Shaped (Shape ns) (row.singleFacts op c) := by
  unfold ScalarRow.singleFacts
  split
  · rename_i vs _
    cases row.eval op c.targs vs with
    | none => exact .nil
    | some v => exact values hr v
  · exact .nil

end Cells

/-- Take a list of facts apart by its writing in the table. -/
local macro "table_cell" : tactic => `(tactic| repeat' first
  | exact interval List.mem_cons_self _ _ _
  | exact hull List.mem_cons_self _ _
  | exact hulls List.mem_cons_self _ _ _
  | exact clamped List.mem_cons_self _ _
  | exact Shaped.nil
  | refine conditional _ ?_
  | refine Shaped.at_int fun _ => ?_
  | refine Shaped.append ?_ ?_
  | refine Shaped.cons ?_ ?_
  | exact Operand.named List.mem_cons_self
  | exact Operand.named (List.mem_cons_of_mem _ List.mem_cons_self)
  | exact Operand.named (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | exact Operand.literal _ _ _
  | refine Operand.add ?_ ?_
  | refine Operand.sub ?_ ?_
  | refine Operand.mul ?_ ?_
  | refine Relation.compare _ ?_ ?_
  | refine Relation.both ?_ ?_
  | refine Relation.defined _ ?_ ?_
  | refine Plain.plain ?_
  | refine Plain.whenC _ ?_
  | refine Plain.whenG ?_ ?_
  | split)

theorem mul_cell (c : FactCtx) : Shaped (Plain two) (mulFacts c) := by
  unfold mulFacts
  table_cell

theorem shl_cell (c : FactCtx) : Shaped (Plain two) (shlFacts c) := by
  unfold shlFacts
  table_cell

/-- `/` alone gives the family. -/
theorem div_cell (c : FactCtx) : Shaped (Body two) (divFacts c) := by
  have plain : ∀ {fs}, Shaped (Plain two) fs → Shaped (Body two) fs := fun h => h.mono fun _ => .simple
  have r : Operand two tR := result List.mem_cons_self
  have a : Operand two (tOpd 0) := first (List.mem_cons_of_mem _ List.mem_cons_self)
  have b : Operand two (tOpd 1) := second
  unfold divFacts
  refine .cons (.simple ?_) (.at_int fun t => .append (plain (hull List.mem_cons_self _ _)) ?_)
  · table_cell
  · split
    · exact .nil
    · refine .append (.cons (.simple ?_) (.cons (.simple ?_) (.cons (.family a b r) .nil))) (plain ?_)
      · exact .plain (.compare _ (.row (.inl rfl) r b) a)
      · exact .plain (.compare _ (.row (.inl rfl) b r) a)
      · table_cell

theorem rem_cell (c : FactCtx) : Shaped (Body two) (remFacts c) := by
  have plain : ∀ {fs}, Shaped (Plain two) fs → Shaped (Body two) fs := fun h => h.mono fun _ => .simple
  have r : Operand two tR := result List.mem_cons_self
  have a : Operand two (tOpd 0) := first (List.mem_cons_of_mem _ List.mem_cons_self)
  have b : Operand two (tOpd 1) := second
  have q : Operand two (.row "/" [] (.cons (tOpd 0) (.cons (tOpd 1) .nil))) := .row (.inr (.inl rfl)) a b
  unfold remFacts
  refine .append (plain ?_) (.at_int fun t => .append (plain (interval List.mem_cons_self _ _ _)) ?_)
  · table_cell
  · split
    · refine .cons (.simple (.whenC _ (.plain (.compare _ r (.sub a (.mul (.literal ..) q)))))) ?_
      refine (div_cell c).map fun f h => h.subst fun x mem => ?_
      have mem : x = "r" ∨ x = "a" ∨ x = "b" := by simpa using mem
      rcases mem with rfl | rfl | rfl
      · exact (congrArg (Operand two) (FactsExact.subst_r_cons ..)).mpr q
      · exact (congrArg (Operand two) (FactsExact.subst_a_r _)).mpr a
      · exact (congrArg (Operand two) (FactsExact.subst_b_r _)).mpr b
    · exact .nil

private theorem one_subst {p : Term} (t : IntTy) :
    Term.substMany [("r", p), ("a", tOne t)] (.name "a") = tOne t := by
  simp [Term.substMany, List.lookup]

private theorem shift_subst {p : Term} (t : IntTy) :
    Term.substMany [("r", p), ("a", tOne t)] (.name "b") = .name "b" := by
  simp [Term.substMany, List.lookup]

theorem shr_cell (c : FactCtx) : Shaped (Body two) (shrFacts c) := by
  have plain : ∀ {fs}, Shaped (Plain two) fs → Shaped (Body two) fs := fun h => h.mono fun _ => .simple
  have r : Operand two tR := result List.mem_cons_self
  have a : Operand two (tOpd 0) := first (List.mem_cons_of_mem _ List.mem_cons_self)
  have b : Operand two (tOpd 1) := second
  have p (t : IntTy) : Operand two (.row "ishl" [] (.cons (tOne t) (.cons (tOpd 1) .nil))) :=
    .row (.inr (.inr rfl)) (.literal ..) b
  have q (t : IntTy) : Operand two (.row "/" [] (.cons (tOpd 0)
      (.cons (.row "ishl" [] (.cons (tOne t) (.cons (tOpd 1) .nil))) .nil))) :=
    .row (.inr (.inl rfl)) a (p t)
  unfold shrFacts
  refine .cons (.simple ?_) (.at_int fun t => .append (plain (hull List.mem_cons_self _ _)) ?_)
  · table_cell
  · split
    · exact .nil
    · refine .cons (.simple (.plain (.compare _ r (q t)))) (.append ?_ ?_)
      · refine (div_cell _).map fun f h => h.subst fun x mem => ?_
        have mem : x = "r" ∨ x = "a" ∨ x = "b" := by simpa using mem
        rcases mem with rfl | rfl | rfl
        · exact (congrArg (Operand two) (FactsExact.subst_r_cons ..)).mpr (q t)
        · exact (congrArg (Operand two) (FactsExact.subst_a_rb ..)).mpr a
        · exact (congrArg (Operand two) (FactsExact.subst_b_rb ..)).mpr (p t)
      · refine (shl_cell _).map fun f h => .simple (h.subst fun x mem => ?_)
        have mem : x = "r" ∨ x = "a" ∨ x = "b" := by simpa using mem
        rcases mem with rfl | rfl | rfl
        · exact (congrArg (Operand two) (FactsExact.subst_r_cons ..)).mpr (p t)
        · exact (congrArg (Operand two) (one_subst t)).mpr (.literal ..)
        · exact (congrArg (Operand two) (shift_subst t)).mpr b

theorem reinterpret_cell (c : FactCtx) : Shaped (Plain one) (reinterpretFacts c) := by
  unfold reinterpretFacts
  table_cell

/-- The names of the result and of the operands. -/
def names (n : Nat) : List String := "r" :: ["a", "b"].take n

/-- The domain of the exact unary row, which a checked row publishes with
its payload. Its site form names the type of the occurrence. -/
def UnaryDomain (op : Op) (f : ResultFact) : Prop :=
  (op = .inegChecked ∨ op = .iabsChecked) ∧ f = .onOk (.plain (exactAtom op.exactOf))

private theorem pair {row : ScalarRow} {res : Ty → Ty} {inv : Inventory} {ctx : List Bound} {op : Op}
    {targs tys : List Ty} {rt : Ty} (h : row.admits inv ctx op targs tys = some rt)
    (eq : row.admits = admitsInt2 res) :
    names tys.length = two := by
  rw [eq] at h
  unfold admitsInt2 at h
  split at h
  · rfl
  · cases h

private theorem shifted {row : ScalarRow} {res : Ty → Ty} {inv : Inventory} {ctx : List Bound} {op : Op}
    {targs tys : List Ty} {rt : Ty} (h : row.admits inv ctx op targs tys = some rt)
    (eq : row.admits = admitsShift res) :
    names tys.length = two := by
  rw [eq] at h
  unfold admitsShift at h
  split at h
  · rfl
  · cases h

private theorem integer {row : ScalarRow} {res : Ty → Ty} {inv : Inventory} {ctx : List Bound} {op : Op}
    {targs tys : List Ty} {rt : Ty} (h : row.admits inv ctx op targs tys = some rt)
    (eq : row.admits = admitsInt1 res) :
    names tys.length = one := by
  rw [eq] at h
  unfold admitsInt1 at h
  split at h
  · rfl
  · cases h

private theorem signed {row : ScalarRow} {res : Ty → Ty} {inv : Inventory} {ctx : List Bound} {op : Op}
    {targs tys : List Ty} {rt : Ty} (h : row.admits inv ctx op targs tys = some rt)
    (eq : row.admits = admitsSigned1 res) :
    names tys.length = one := by
  rw [eq] at h
  unfold admitsSigned1 at h
  split at h
  · rfl
  · cases h

private theorem converted {row : ScalarRow} {sel : List Bound → Op → List Ty → Bool}
    {inv : Inventory} {ctx : List Bound} {op : Op} {targs tys : List Ty} {rt : Ty}
    (h : row.admits inv ctx op targs tys = some rt) (eq : row.admits = admitsConv sel) :
    names tys.length = one := by
  rw [eq] at h
  unfold admitsConv at h
  split at h
  · rfl
  · cases h

private theorem any_converted {row : ScalarRow} {ok : NumTy → NumTy → Bool} {res : Ty → Ty}
    {inv : Inventory} {ctx : List Bound} {op : Op} {targs tys : List Ty} {rt : Ty}
    (h : row.admits inv ctx op targs tys = some rt)
    (eq : row.admits = admitsAnyConv ok res) : names tys.length = one := by
  rw [eq] at h
  unfold admitsAnyConv at h
  split at h
  · rfl
  · cases h

/-- What one row's facts cell gives. -/
def Cell (row : ScalarRow) : Prop :=
  ∀ op c rt, row.ops.contains op = true →
    row.admits (Inventory.of []) [] op c.targs c.tys = some rt →
      ∀ f ∈ row.facts op c, Shape (names c.tys.length) f ∨ UnaryDomain op f

private theorem of_plain {ns : List String} {n : Nat} {op : Op} {fs : List ResultFact} (eq : names n = ns)
    (h : Shaped (Plain ns) fs) : ∀ f ∈ fs, Shape (names n) f ∨ UnaryDomain op f := by
  intro f mem
  rw [eq]
  exact .inl (.body (.simple (h f mem)))

private theorem of_body {ns : List String} {n : Nat} {op : Op} {fs : List ResultFact} (eq : names n = ns)
    (h : Shaped (Body ns) fs) : ∀ f ∈ fs, Shape (names n) f ∨ UnaryDomain op f := by
  intro f mem
  rw [eq]
  exact .inl (.body (h f mem))

private theorem empty {row : ScalarRow} (h : ∀ op c, row.facts op c = []) : Cell row := by
  intro op c rt _ _ f mem
  rw [h] at mem
  exact absurd mem List.not_mem_nil

/-- The exact row's facts, of the payload that a checked row gives. -/
private theorem of_checked {ns : List String} {n : Nat} {op : Op} {c : FactCtx} (eq : names n = ns)
    (atom : Relation ns (exactAtom op.exactOf)) (h : Shaped (Body ns) (exactFacts c op.exactOf)) :
    ∀ f ∈ checkedFacts op c, Shape (names n) f ∨ UnaryDomain op f := by
  intro f mem
  rw [eq]
  rcases List.mem_cons.mp mem with rfl | tail
  · exact .inl (.payload (.simple (.plain atom)))
  · obtain ⟨g, inner, rfl⟩ := List.mem_map.mp tail
    exact .inl (.payload (h g inner))

private theorem checked_unary {n : Nat} {op : Op} {c : FactCtx} (eq : names n = one)
    (known : op = .inegChecked ∨ op = .iabsChecked) (h : Shaped (Plain one) (exactFacts c op.exactOf)) :
    ∀ f ∈ checkedFacts op c, Shape (names n) f ∨ UnaryDomain op f := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact .inr ⟨known, rfl⟩
  · obtain ⟨g, inner, rfl⟩ := List.mem_map.mp tail
    rw [eq]
    exact .inl (.payload (.simple (h g inner)))

private theorem add_cell (c : FactCtx) : Shaped (Plain two) (rowAdd.facts .add c) := by
  dsimp only [rowAdd]
  table_cell

private theorem sub_cell (c : FactCtx) : Shaped (Plain two) (rowSub.facts .sub c) := by
  dsimp only [rowSub]
  table_cell

private theorem ineg_cell (c : FactCtx) : Shaped (Plain one) (rowIneg.facts .ineg c) := by
  dsimp only [rowIneg]
  table_cell

private theorem iabs_cell (c : FactCtx) : Shaped (Plain one) (rowIabs.facts .iabs c) := by
  dsimp only [rowIabs]
  table_cell

private theorem atom {op : Op} (h : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .rem) :
    Relation two (exactAtom op) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact .defined _ (first (List.mem_cons_of_mem _ List.mem_cons_self)) second

private theorem exact_cells : ∀ row ∈ exactRows, Cell row := by
  intro row mem
  have body : ∀ {fs}, Shaped (Plain two) fs → Shaped (Body two) fs := fun h => h.mono fun _ => .simple
  simp only [exactRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ c _ _ h => of_plain (pair h rfl) (add_cell c)
  · exact fun _ c _ _ h => of_plain (pair h rfl) (sub_cell c)
  · exact fun _ c _ _ h => of_plain (pair h rfl) (mul_cell c)
  · exact fun _ c _ _ h => of_body (pair h rfl) (div_cell c)
  · exact fun _ c _ _ h => of_body (pair h rfl) (rem_cell c)
  · exact fun _ c _ _ h => of_plain (signed h rfl) (ineg_cell c)
  · exact fun _ c _ _ h => of_plain (signed h rfl) (iabs_cell c)
  · exact fun _ c _ _ h => of_plain (shifted h rfl) (shl_cell c)
  · exact fun _ c _ _ h => of_body (shifted h rfl) (shr_cell c)
  · exact empty fun _ _ => rfl
  · exact empty fun _ _ => rfl
  · exact empty fun _ _ => rfl
  · intro op c _ known h
    have : op = .addChecked ∨ op = .subChecked ∨ op = .mulChecked := by
      simpa [rowChecked3] using known
    rcases this with rfl | rfl | rfl
    · exact of_checked (pair h rfl) (atom (.inl rfl)) (body (add_cell c))
    · exact of_checked (pair h rfl) (atom (.inr (.inl rfl))) (body (sub_cell c))
    · exact of_checked (pair h rfl) (atom (.inr (.inr (.inl rfl)))) (body (mul_cell c))
  · intro op c _ known h
    have : op = .divChecked ∨ op = .remChecked := by simpa [rowCheckedDiv] using known
    rcases this with rfl | rfl
    · exact of_checked (pair h rfl) (atom (.inr (.inr (.inr (.inl rfl))))) (div_cell c)
    · exact of_checked (pair h rfl) (atom (.inr (.inr (.inr (.inr rfl))))) (rem_cell c)
  · intro op c _ known h
    have : op = .inegChecked ∨ op = .iabsChecked := by simpa [rowChecked1] using known
    refine checked_unary (signed h rfl) this ?_
    rcases this with rfl | rfl
    · exact ineg_cell c
    · exact iabs_cell c

private theorem addWrap_row : Cell rowAddWrap := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  change Shaped _ (addWrapFacts c)
  unfold addWrapFacts
  table_cell

private theorem subWrap_row : Cell rowSubWrap := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  change Shaped _ (subWrapFacts c)
  unfold subWrapFacts
  table_cell

private theorem mulWrap_row : Cell rowMulWrap := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowMulWrap, int2Total]
  table_cell

private theorem inegWrap_row : Cell rowInegWrap := by
  refine fun _ c _ _ h => of_plain (signed h rfl) ?_
  dsimp only [rowInegWrap, signed1Total]
  table_cell

private theorem iabsWrap_row : Cell rowIabsWrap := by
  refine fun _ c _ _ h => of_plain (signed h rfl) ?_
  dsimp only [rowIabsWrap, signed1Total]
  table_cell

private theorem ishrWrap_row : Cell rowIshrWrap := by
  refine fun _ c _ _ h => of_plain (shifted h rfl) ?_
  dsimp only [rowIshrWrap, shiftTotal]
  table_cell

private theorem addSat_row : Cell rowAddSat := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowAddSat, int2Total]
  table_cell

private theorem subSat_row : Cell rowSubSat := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowSubSat, int2Total]
  table_cell

private theorem mulSat_row : Cell rowMulSat := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowMulSat, int2Total]
  table_cell

private theorem imin_row : Cell rowImin := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowImin, int2Total]
  table_cell

private theorem imax_row : Cell rowImax := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowImax, int2Total]
  table_cell

private theorem imulhi_row : Cell rowImulhi := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowImulhi, int2Total]
  table_cell

private theorem iand_row : Cell rowIand := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowIand, int2Total]
  table_cell

private theorem ior_row : Cell rowIor := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowIor, int2Total]
  table_cell

private theorem ixor_row : Cell rowIxor := by
  refine fun _ c _ _ h => of_plain (pair h rfl) ?_
  dsimp only [rowIxor, int2Total]
  table_cell

private theorem inot_row : Cell rowInot := by
  refine fun _ c _ _ h => of_plain (integer h rfl) ?_
  dsimp only [rowInot, int1Total]
  table_cell

private theorem ipopcount_row : Cell rowIpopcount := by
  refine fun _ c _ _ h => of_plain (integer h rfl) ?_
  dsimp only [rowIpopcount, int1Total]
  table_cell

private theorem iclz_row : Cell rowIclz := by
  refine fun _ c _ _ h => of_plain (integer h rfl) ?_
  dsimp only [rowIclz, int1Total]
  table_cell

private theorem ictz_row : Cell rowIctz := by
  refine fun _ c _ _ h => of_plain (integer h rfl) ?_
  dsimp only [rowIctz, int1Total]
  table_cell

private theorem other_cells : ∀ row ∈ intOtherRows, Cell row := by
  intro row mem
  simp only [intOtherRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact addWrap_row
  · exact subWrap_row
  · exact mulWrap_row
  · exact inegWrap_row
  · exact iabsWrap_row
  · exact fun _ c _ _ h => of_plain (shifted h rfl) (shl_cell c)
  · exact ishrWrap_row
  · exact addSat_row
  · exact subSat_row
  · exact mulSat_row
  · exact imin_row
  · exact imax_row
  · exact imulhi_row
  · exact iand_row
  · exact ior_row
  · exact ixor_row
  · exact inot_row
  · exact empty fun _ _ => rfl
  · exact ipopcount_row
  · exact iclz_row
  · exact ictz_row
  · exact empty fun _ _ => rfl
  · exact empty fun _ _ => rfl

private theorem same_cell : Shaped (Plain one) factEqOperand :=
  .cons (.plain (.compare _ (result List.mem_cons_self) (first (List.mem_cons_of_mem _ List.mem_cons_self)))) .nil

private theorem reinterpret_row : Cell rowReinterpretInt := by
  intro op c _ _ h
  refine of_plain ?_ (reinterpret_cell c)
  dsimp only [rowReinterpretInt] at h
  split at h
  · rename_i eq
    rw [eq]
    rfl
  · cases h

private theorem same_row : Cell rowCvtSame := by
  intro op c _ _ h
  refine of_plain (converted h rfl) ?_
  dsimp only [rowCvtSame, cvtRow]
  split
  · exact same_cell
  · exact .nil

private theorem narrow_row : Cell rowCvtIntInt :=
  fun _ _ _ _ h => of_plain (converted h rfl) same_cell

private theorem checked_row : Cell rowCvtChecked := by
  intro op c _ _ h f mem
  rw [any_converted (ok := fun _ _ => true) (res := fun d => Ty.result d Ty.narrowError) h rfl]
  dsimp only [rowCvtChecked] at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    exact .inl (.payload (.simple (same_cell _ List.mem_cons_self)))
  · exact absurd mem List.not_mem_nil

private theorem rest_cells : ∀ row ∈ restRows, Cell row := by
  intro row mem
  simp only [restRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact empty fun _ _ => rfl
    | exact reinterpret_row
    | exact same_row
    | exact narrow_row
    | exact checked_row

theorem step_shape {op : Op} {row : ScalarRow} {c : FactCtx} {rt : Ty}
    (selected : op.select? (Inventory.of []) [] c.targs c.tys = some (row, rt)) :
    ∀ f ∈ row.stepFacts op c, Shape (names c.tys.length) f ∨ UnaryDomain op f := by
  obtain ⟨mem, known, admitted⟩ := Op.select?_some selected
  intro f hit
  rcases List.mem_append.mp hit with cell | value
  · have at_row : Cell row := by
      rcases scalarRows_grouped row mem with h | h | h
      · exact exact_cells row h
      · exact other_cells row h
      · exact rest_cells row h
    exact at_row op c rt known admitted f cell
  · exact .inl (single List.mem_cons_self row op c f value)

#print axioms step_shape

/-! ## Equal operands give equal relations -/

section Transfer

variable {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts} {env : FactEnv}
    {ns : List String} {m : List (String × Term)}

/-- The site's term of each name has the type and value the table gives
that name. -/
def Reads (fr : RelFrame (siteRelSetting src)) (lay : Layouts) (env : FactEnv) (ns : List String)
    (m : List (String × Term)) : Prop :=
  ∀ x ∈ ns, OperandAt fr lay env ((Term.name x).substMany m) (.name x)

theorem Operand.reading {t : Term} (h : Operand ns t) (reads : Reads fr lay env ns m) :
    OperandAt fr lay env (t.substMany m) t := by
  induction h with
  | literal w s z => exact ⟨rfl, rfl⟩
  | named mem => exact reads _ mem
  | @add a b _ _ left right =>
    change OperandAt fr lay env (.add (a.substMany m) (b.substMany m)) (.add a b)
    exact ⟨by simp only [typeOf, left.type]; rfl, by simp only [evalVal, left.value, right.value]⟩
  | @sub a b _ _ left right =>
    change OperandAt fr lay env (.sub (a.substMany m) (b.substMany m)) (.sub a b)
    exact ⟨by simp only [typeOf, left.type]; rfl, by simp only [evalVal, left.value, right.value]⟩
  | @mul a b _ _ left right =>
    change OperandAt fr lay env (.mul (a.substMany m) (b.substMany m)) (.mul a b)
    exact ⟨by simp only [typeOf, left.type]; rfl, by simp only [evalVal, left.value, right.value]⟩
  | row known _ _ left right => exact binary_operand known left right

theorem Relation.same {r : Rel} (h : Relation ns r) (reads : Reads fr lay env ns m) :
    evalRel (siteRelSetting src) fr (r.substMany m) =
      evalRel _ (factFrame (Inventory.of []) [] lay env) r := by
  induction h with
  | @compare op a b left right =>
    change evalRel _ fr (.cmp op (a.substMany m) (b.substMany m)) = _
    simp only [evalRel, (left.reading reads).value, (right.reading reads).value]
  | @both p q _ _ left right =>
    change evalRel _ fr (.truth2 .band (p.substMany m) (q.substMany m)) = _
    simp only [evalRel, left, right]
  | @defined q a b left right =>
    change evalRel _ fr (.defined q (a.substMany m) (b.substMany m)) = _
    obtain ⟨leftType, leftValue⟩ := left.reading reads
    obtain ⟨rightType, rightValue⟩ := right.reading reads
    simp only [evalRel, evalQuery, typesOf, evalVals, leftType, leftValue, rightType, rightValue]
    cases typeOf (factSetting (Inventory.of []) [] lay)
        (factFrame (Inventory.of []) [] lay env).tyOf a <;>
      cases typeOf (factSetting (Inventory.of []) [] lay)
        (factFrame (Inventory.of []) [] lay env).tyOf b <;>
      cases evalVal (factSetting (Inventory.of []) [] lay) (factFrame (Inventory.of []) [] lay env) a <;>
      cases evalVal (factSetting (Inventory.of []) [] lay) (factFrame (Inventory.of []) [] lay env) b <;>
      rfl

/-- The instance judgment reads the conjuncts one by one. -/
theorem parts_hold {ρ : RelSetting} {f : RelFrame ρ} (p : Rel) :
    (∀ q ∈ resultParts p, evalRel ρ f q = some true) ↔ evalRel ρ f p = some true := by
  induction p with
  | truth2 k a b left right =>
    cases k with
    | band =>
      simp only [resultParts, List.mem_append, or_imp, forall_and, left, right, evalRel]
      cases evalRel ρ f a <;> cases evalRel ρ f b <;> simp
    | _ => simp [resultParts]
  | _ => simp [resultParts]

theorem Relation.parts {p : Rel} (h : Relation ns p) : ∀ q ∈ resultParts p, Relation ns q := by
  induction h with
  | compare op left right =>
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact .compare op left right
  | both _ _ left right =>
    intro q mem
    exact (List.mem_append.mp mem).elim (left q) (right q)
  | defined d left right =>
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact .defined d left right

end Transfer

/-! ## A published clause holds -/

/-- What a site writes for the names of the table. -/
def binding (v : String) (args : List Term) (ok : Bool) : List (String × Term) :=
  ("r", if ok then Term.payload (.name v) "Ok" "value" else .name v) ::
    args.zipIdx.map fun (t, i) => (opdName i, t)

def routed (v : String) (ok : Bool) : Option (String × String) := if ok then some (v, "Ok") else none

section Published

variable {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts} {env : FactEnv}
    {ns : List String} {occ : Occurrence} {v : String} {args : List Term} {ok : Bool}
    {s : Stated} {route : Option (String × String)}

theorem plain_clauses {p : Rel} (h : Relation ns p) (guards : List Rel) :
    resultClauses occ v args guards ok (.plain p) =
      if (guards.map (·.substMany (binding v args ok))).isEmpty then
        (resultParts (p.substMany (binding v args ok))).map fun q => (Stated.rel q, routed v ok)
      else
        let gs := guards.map (·.substMany (binding v args ok))
        let ps := resultParts (p.substMany (binding v args ok))
        [(.range { name := "", binders := [], guards := gs, concl := ps }, routed v ok)] := by
  cases h <;> cases ok <;> rfl

/-- The guards of the table become the guards of one clause. -/
theorem plain_holds {f : ResultFact} (h : Plain ns f) (guards : List Rel)
    (formed : ∀ g ∈ guards, Relation ns g) (reads : Reads fr lay env ns (binding v args ok))
    (table : (∀ g ∈ guards, relHolds (Inventory.of []) [] lay env g) → f.Holds (Inventory.of []) [] lay env)
    (mem : (s, route) ∈ resultClauses occ v args guards ok f) :
    route = routed v ok ∧ Holds _ fr s := by
  induction h generalizing guards with
  | @plain p shape =>
    rw [plain_clauses shape] at mem
    cases guards with
    | nil =>
      obtain ⟨q, part, eq⟩ := List.mem_map.mp mem
      cases eq
      refine ⟨rfl, (parts_hold _).mpr ?_ q part⟩
      exact (shape.same reads).trans (table fun _ h => absurd h List.not_mem_nil)
    | cons g gs =>
      cases List.mem_singleton.mp mem
      refine ⟨rfl, fun q part _ holds => (parts_hold _).mpr ?_ q part⟩
      refine (shape.same reads).trans (table fun d old => ?_)
      exact ((formed d old).same reads).symm.trans (holds _ (List.mem_map.mpr ⟨d, old, rfl⟩))
  | @whenC c f _ ih =>
    cases c with
    | false => exact absurd mem List.not_mem_nil
    | true => exact ih guards formed (fun h => table h rfl) mem
  | @whenG g f shape _ ih =>
    refine ih (guards ++ resultParts g) (fun d old => ?_) (fun all => ?_) mem
    · exact (List.mem_append.mp old).elim (formed d) (shape.parts d)
    · exact table (fun d old => all d (List.mem_append_left _ old))
        ((parts_hold g).mp fun d old => all d (List.mem_append_right _ old))

theorem body_holds {f : ResultFact} (h : Body ns f) (reads : Reads fr lay env ns (binding v args ok))
    (under : ∀ z, Reads (fr.bind "%quotient bound" z) lay env ns (binding v args ok))
    (table : f.Holds (Inventory.of []) [] lay env)
    (mem : (s, route) ∈ resultClauses occ v args [] ok f) : route = routed v ok ∧ Holds _ fr s := by
  cases h with
  | simple shape =>
    exact plain_holds shape [] (fun _ h => absurd h List.not_mem_nil) reads (fun _ => table) mem
  | @family x y q left right result =>
    change (s, route) ∈ [(Stated.range (clause (x.substMany (binding v args ok))
      (y.substMany (binding v args ok)) (q.substMany (binding v args ok))), routed v ok)] at mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl, division_under table (fun z => (left.reading (under z)).value)
      (fun z => (right.reading (under z)).value) fun z => (result.reading (under z)).value⟩

/-- A fact of the payload holds where the result has the variant `Ok`. -/
theorem shape_holds {f : ResultFact} (h : Shape ns f)
    (reads : Reads fr lay env ns (binding v args false))
    (under : ∀ z, Reads (fr.bind "%quotient bound" z) lay env ns (binding v args false))
    (paid : (∃ make, f = .onOk make) → ∀ z, (List.lookup "r" env).map (·.1) = some (okValue z) →
      Reads fr lay (okEnv env z) ns (binding v args true) ∧
      ∀ j, Reads (fr.bind "%quotient bound" j) lay (okEnv env z) ns (binding v args true))
    (table : f.Holds (Inventory.of []) [] lay env)
    (mem : (s, route) ∈ resultClauses occ v args [] false f) :
    route = none ∧ Holds _ fr s ∨
      (∃ make, f = .onOk make) ∧ ∀ z, (List.lookup "r" env).map (·.1) = some (okValue z) →
        route = some (v, "Ok") ∧ Holds _ fr s := by
  cases h with
  | body shape => exact .inl (body_holds shape reads under table mem)
  | payload shape =>
    exact .inr ⟨⟨_, rfl⟩, fun z eq =>
      body_holds shape (paid ⟨_, rfl⟩ z eq).1 (paid ⟨_, rfl⟩ z eq).2 (table z eq) mem⟩

end Published

#print axioms Relation.same
#print axioms shape_holds

end Kernel.OperationFacts
