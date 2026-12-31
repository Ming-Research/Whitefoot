module

public import Whitefoot.ExpansionLimit
public import Whitefoot.TypeProof.SelectedArguments

/-! # The numbers of shared subterms

A row stands for one term, and no two rows stand for the same one. So two
vectors with numbers in one table are equal exactly when their numbers are.
Each visited node makes at most one lookup, which reads each row once. -/

@[expose] public section


namespace Kernel.L3.ExpansionLimit

open Modules (DeclRef)

variable {rows : List Row} {n m : Node} {a b : Argument} {i j k : Nat} {is js : List Nat}
  {xs ys : List Argument} {t u v : Table}

/-! ## What a row stands for -/

def termAt (rows : List Row) (i : Nat) : Option Argument := rows[i]?.map Row.term

def Named (rows : List Row) (is : List Nat) (xs : List Argument) : Prop :=
  is.map (termAt rows) = xs.map some

def atomic : Argument → Prop
  | .nominal .. | .function .. | .constant (.op ..) => False
  | _ => True

def Stands (rows : List Row) : Node → Argument → Prop
  | .atom b, a => a = b ∧ atomic b
  | .nominal d is, a => ∃ xs, a = .nominal d xs ∧ Named rows is xs
  | .function r is, a => ∃ xs, a = .function r xs ∧ Named rows is xs
  | .op o i j, a => ∃ x y, a = .constant (.op o x y) ∧
      termAt rows i = some (.constant x) ∧ termAt rows j = some (.constant y)

structure Sound (rows : List Row) : Prop where
  stands : ∀ r ∈ rows, Stands rows r.node r.term
  once : ∀ i j a, termAt rows i = some a → termAt rows j = some a → i = j

theorem sound_nil : Sound ({} : Table).rows :=
  ⟨fun _ h => (by cases h), fun _ _ _ h => (by simp [termAt] at h)⟩

theorem Named.unique (hi : Named rows is xs) (sound : Sound rows) (hj : Named rows js xs) : is = js := by
  unfold Named at hi hj
  induction is generalizing js xs with
  | nil =>
    cases xs with
    | nil =>
      cases js with
      | nil => rfl
      | cons => simp at hj
    | cons => simp at hi
  | cons i is ih =>
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      cases js with
      | nil => simp at hj
      | cons j js =>
        simp only [List.map_cons, List.cons.injEq] at hi hj
        rw [sound.once i j a hi.1 hj.1, ih hi.2 hj.2]

private theorem somes {xs ys : List Argument} (h : xs.map some = ys.map some) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih h.2]

theorem Named.terms (hx : Named rows is xs) (hy : Named rows is ys) : xs = ys :=
  somes (Eq.trans (Eq.symm hx) hy)

theorem termAt_append (l : List Row) (h : termAt rows i = some a) : termAt (rows ++ l) i = some a := by
  unfold termAt at h ⊢
  obtain ⟨r, hr, _⟩ := Option.map_eq_some_iff.mp h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]
  exact h

theorem Named.append (h : Named rows is xs) (l : List Row) : Named (rows ++ l) is xs := by
  unfold Named at h ⊢
  induction is generalizing xs with
  | nil => exact h
  | cons i is ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨termAt_append l h.1, ih h.2⟩

theorem Stands.append (h : Stands rows n a) (l : List Row) : Stands (rows ++ l) n a := by
  cases n with
  | atom => exact h
  | nominal | function =>
    obtain ⟨xs, eq, named⟩ := h
    exact ⟨xs, eq, named.append l⟩
  | op =>
    obtain ⟨x, y, eq, hx, hy⟩ := h
    exact ⟨x, y, eq, termAt_append l hx, termAt_append l hy⟩

theorem Stands.term (h : Stands rows n a) (g : Stands rows n b) : a = b := by
  cases n with
  | atom => exact Eq.trans h.1 (Eq.symm g.1)
  | nominal | function =>
    obtain ⟨xs, rfl, hx⟩ := h
    obtain ⟨ys, rfl, hy⟩ := g
    rw [hx.terms hy]
  | op =>
    obtain ⟨x, y, rfl, hx, hy⟩ := h
    obtain ⟨z, w, rfl, hz, hw⟩ := g
    rw [hx] at hz
    rw [hy] at hw
    cases hz
    cases hw
    rfl

theorem Stands.node (sound : Sound rows) (h : Stands rows n a) (g : Stands rows m a) : n = m := by
  cases n with
  | atom b =>
    obtain ⟨rfl, hb⟩ := h
    cases m with
    | atom c => rw [g.1]
    | nominal | function =>
      obtain ⟨xs, rfl, _⟩ := g
      exact False.elim hb
    | op =>
      obtain ⟨x, y, rfl, _⟩ := g
      exact False.elim hb
  | nominal d is =>
    obtain ⟨xs, rfl, hx⟩ := h
    cases m with
    | atom c =>
      obtain ⟨rfl, hc⟩ := g
      exact False.elim hc
    | nominal e js =>
      obtain ⟨ys, eq, hy⟩ := g
      cases eq
      rw [hx.unique sound hy]
    | function =>
      obtain ⟨_, eq, _⟩ := g
      cases eq
    | op =>
      obtain ⟨_, _, eq, _⟩ := g
      cases eq
  | function d is =>
    obtain ⟨xs, rfl, hx⟩ := h
    cases m with
    | atom c =>
      obtain ⟨rfl, hc⟩ := g
      exact False.elim hc
    | function e js =>
      obtain ⟨ys, eq, hy⟩ := g
      cases eq
      rw [hx.unique sound hy]
    | nominal =>
      obtain ⟨_, eq, _⟩ := g
      cases eq
    | op =>
      obtain ⟨_, _, eq, _⟩ := g
      cases eq
  | op o i j =>
    obtain ⟨x, y, rfl, hx, hy⟩ := h
    cases m with
    | atom c =>
      obtain ⟨rfl, hc⟩ := g
      exact False.elim hc
    | op p k l =>
      obtain ⟨z, w, eq, hz, hw⟩ := g
      cases eq
      rw [sound.once i k _ hx hz, sound.once j l _ hy hw]
    | nominal | function =>
      obtain ⟨_, eq, _⟩ := g
      cases eq

/-! ## Growth -/

/-- `u` is `t` after at most `k` lookups. -/
structure Grown (t u : Table) (k : Nat) : Prop where
  rows : ∃ l, u.rows = t.rows ++ l
  size : u.rows.length ≤ t.rows.length + k
  read : u.read ≤ t.read + k * (t.rows.length + k)

theorem Grown.refl (t : Table) (k : Nat) : Grown t t k :=
  ⟨⟨[], (List.append_nil _).symm⟩, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem Grown.trans (h : Grown t u j) (g : Grown u v k) : Grown t v (j + k) := by
  obtain ⟨l, hl⟩ := h.rows
  obtain ⟨l', hl'⟩ := g.rows
  have size := h.size
  have size' := g.size
  have read := h.read
  have read' := g.read
  refine ⟨⟨l ++ l', by rw [hl', hl, List.append_assoc]⟩, by omega, ?_⟩
  have first : j * (t.rows.length + j) ≤ j * (t.rows.length + (j + k)) :=
    Nat.mul_le_mul_left _ (by omega)
  have second : k * (u.rows.length + k) ≤ k * (t.rows.length + (j + k)) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul]
  omega

theorem intern_grown : Grown t (intern n a t).2 1 := by
  unfold intern
  split
  · refine ⟨⟨[], (List.append_nil _).symm⟩, Nat.le_succ _, ?_⟩
    show t.read + t.rows.length ≤ t.read + 1 * (t.rows.length + 1)
    omega
  · refine ⟨⟨_, rfl⟩, by simp, ?_⟩
    show t.read + t.rows.length ≤ t.read + 1 * (t.rows.length + 1)
    omega

private theorem last_term {r : Row} (h : termAt (rows ++ [r]) i = some a) :
    termAt rows i = some a ∨ i = rows.length ∧ a = r.term := by
  unfold termAt at h ⊢
  by_cases lt : i < rows.length
  · rw [List.getElem?_append_left lt] at h
    exact .inl h
  · rw [List.getElem?_append_right (by omega)] at h
    cases e : i - rows.length with
    | zero =>
      rw [e] at h
      exact .inr ⟨by omega, by simpa using h.symm⟩
    | succ k =>
      rw [e] at h
      simp at h

theorem intern_spec (sound : Sound t.rows) (h : Stands t.rows n a) :
    Sound (intern n a t).2.rows ∧ termAt (intern n a t).2.rows (intern n a t).1 = some a := by
  unfold intern
  split
  · rename_i i hit
    refine ⟨sound, ?_⟩
    obtain ⟨lt, eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    have node : t.rows[i].node = n := by simpa using eq
    have st := sound.stands _ (List.getElem_mem lt)
    rw [node] at st
    show (t.rows[i]?).map Row.term = some a
    rw [List.getElem?_eq_getElem lt]
    exact congrArg some (st.term h)
  · rename_i miss
    have absent : ∀ i, termAt t.rows i ≠ some a := by
      intro i hi
      obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp hi
      have mem := List.mem_of_getElem? hr
      have st := sound.stands r mem
      rw [eq] at st
      have no := List.findIdx?_eq_none_iff.mp miss r mem
      simp [st.node sound h] at no
    refine ⟨⟨fun r hr => ?_, fun i j b hi hj => ?_⟩, ?_⟩
    · rcases List.mem_append.mp hr with old | new
      · exact (sound.stands r old).append _
      · rw [List.mem_singleton.mp new]
        exact h.append _
    · rcases last_term hi with hi | ⟨ei, ai⟩ <;> rcases last_term hj with hj | ⟨ej, aj⟩
      · exact sound.once i j b hi hj
      · exact absurd (hi.trans (congrArg some aj)) (absent i)
      · exact absurd (hj.trans (congrArg some ai)) (absent j)
      · exact ei.trans ej.symm
    · show termAt (t.rows ++ [⟨n, a⟩]) t.rows.length = some a
      simp [termAt]

/-! ## Constants -/

def Numbers (rows : List Row) (env : Numbered) : Prop := ∀ x ∈ env, termAt rows x.2 = some x.1

theorem Numbers.append {env : Numbered} (h : Numbers rows env) (l : List Row) :
    Numbers (rows ++ l) env := fun x hx => termAt_append l (h x hx)

theorem zip_numbers (h : Named rows is xs) : Numbers rows (xs.zip is) ∧ (xs.zip is).map Prod.fst = xs := by
  unfold Named at h
  induction xs generalizing is with
  | nil => exact ⟨fun _ hx => by simp at hx, by simp⟩
  | cons a xs ih =>
    cases is with
    | nil => simp at h
    | cons i is =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨numbers, args⟩ := ih h.2
      rw [List.zip_cons_cons]
      refine ⟨fun x hx => ?_, by rw [List.map_cons, args]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact numbers x hx

private theorem constants_fst (env : Numbered) :
    constants (env.map Prod.fst) = (numberedConstants env).map Prod.fst := by
  induction env with
  | nil => rfl
  | cons x env ih =>
    obtain ⟨a, i⟩ := x
    unfold constants numberedConstants at ih ⊢
    cases a <;> simp only [List.map_cons, List.filterMap_cons, ih]

private theorem numberedConstants_mem {env : Numbered} {x : CArg × Nat} (h : x ∈ numberedConstants env) :
    (.constant x.1, x.2) ∈ env := by
  obtain ⟨⟨a, i⟩, mem, eq⟩ := List.mem_filterMap.mp h
  cases a with
  | constant c =>
    cases Option.some.inj eq
    exact mem
  | _ => cases eq

private theorem folded_form (o : String) (a b : CArg) :
    folded o a b = .op o a b ∨ ∃ v, folded o a b = .lit v := by
  unfold folded
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

private theorem folded_subst (ρ : List CArg) (o : String) (a b : CArg) :
    (CArg.op o a b).subst ρ = folded o (a.subst ρ) (b.subst ρ) := by
  rw [CArg.subst]
  generalize a.subst ρ = x
  generalize b.subst ρ = y
  cases x <;> cases y <;> first
    | rfl
    | (unfold folded; dsimp only; split <;> rfl)

/-- The value `internConst` gives. -/
def constValue (subst : Bool) (env : Numbered) (c : CArg) : CArg :=
  match subst with
  | true => c.subst ((numberedConstants env).map Prod.fst)
  | false => c

private theorem internOp_grown {o : String} {x y : CArg × Nat} {c : CArg} :
    Grown t (internOp o x y c t).2 1 := by
  unfold internOp
  split <;> exact intern_grown

private theorem internOp_spec {o : String} {x y : CArg × Nat} {c : CArg} (sound : Sound t.rows)
    (hx : termAt t.rows x.2 = some (.constant x.1)) (hy : termAt t.rows y.2 = some (.constant y.1))
    (form : c = .op o x.1 y.1 ∨ ∃ v, c = .lit v) :
    Sound (internOp o x y c t).2.rows ∧
      termAt (internOp o x y c t).2.rows (internOp o x y c t).1 = some (.constant c) := by
  rcases form with rfl | ⟨v, rfl⟩
  · exact intern_spec (n := .op o x.2 y.2) (a := .constant (.op o x.1 y.1)) sound ⟨x.1, y.1, rfl, hx, hy⟩
  · exact intern_spec (n := .atom (.constant (.lit v))) (a := .constant (.lit v)) sound ⟨rfl, trivial⟩

theorem internConst_grown (subst : Bool) (env : Numbered) (c : CArg) (t : Table) :
    Grown t (internConst subst env c t).2 (constNodes c) := by
  induction c generalizing t with
  | lit | named =>
    show Grown t _ 1
    rw [internConst]
    exact intern_grown
  | param j =>
    show Grown t _ 1
    rw [internConst]
    split
    · exact .refl t 1
    · exact intern_grown
  | op o a b left right =>
    show Grown t _ (constNodes a + constNodes b + 1)
    rw [internConst]
    exact ((left t).trans (right _)).trans internOp_grown

theorem internConst_spec {subst : Bool} {env : Numbered} (keep : subst = false → env = []) (c : CArg)
    (t : Table) (sound : Sound t.rows) (numbers : Numbers t.rows env) :
    Sound (internConst subst env c t).2.rows ∧
      termAt (internConst subst env c t).2.rows (internConst subst env c t).1.2 =
        some (.constant (internConst subst env c t).1.1) ∧
      (internConst subst env c t).1.1 = constValue subst env c := by
  induction c generalizing t with
  | lit n =>
    rw [internConst]
    obtain ⟨s, h⟩ := intern_spec (n := .atom (.constant (.lit n))) (a := .constant (.lit n)) sound
      ⟨rfl, trivial⟩
    exact ⟨s, h, by cases subst <;> rfl⟩
  | named n =>
    rw [internConst]
    obtain ⟨s, h⟩ := intern_spec (n := .atom (.constant (.named n))) (a := .constant (.named n)) sound
      ⟨rfl, trivial⟩
    exact ⟨s, h, by cases subst <;> rfl⟩
  | param j =>
    rw [internConst]
    split
    · rename_i x hit
      refine ⟨sound, numbers _ (numberedConstants_mem (List.mem_of_getElem? hit)), ?_⟩
      cases subst with
      | true =>
        show x.1 = (CArg.param j).subst _
        rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_map, hit]
        rfl
      | false =>
        rw [keep rfl] at hit
        simp [numberedConstants] at hit
    · rename_i miss
      obtain ⟨s, h⟩ := intern_spec (n := .atom (.constant (.param j))) (a := .constant (.param j)) sound
        ⟨rfl, trivial⟩
      refine ⟨s, h, ?_⟩
      cases subst with
      | true =>
        show CArg.param j = (CArg.param j).subst _
        rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_map, miss]
        rfl
      | false => rfl
  | op o a b left right =>
    rw [internConst]
    dsimp only
    obtain ⟨sa, ta, va⟩ := left t sound numbers
    obtain ⟨l, more⟩ := (internConst_grown subst env a t).rows
    obtain ⟨sb, tb, vb⟩ := right (internConst subst env a t).2 sa (by rw [more]; exact numbers.append l)
    obtain ⟨l', more'⟩ := (internConst_grown subst env b (internConst subst env a t).2).rows
    have ta' := termAt_append l' ta
    rw [← more'] at ta'
    have form : ∀ x y : CArg, joined subst o x y = .op o x y ∨ ∃ v, joined subst o x y = .lit v := by
      intro x y
      cases subst with
      | true => exact folded_form o x y
      | false => exact .inl rfl
    obtain ⟨s, h⟩ := internOp_spec sb ta' tb (form _ _)
    refine ⟨s, h, ?_⟩
    rw [va, vb]
    cases subst with
    | true => exact (folded_subst _ o a b).symm
    | false => rfl

/-! ## Arguments -/

/-- The term `internArg` gives. -/
def Value (subst : Bool) (env : Numbered) (a b : Argument) : Prop :=
  match subst with
  | true => substitute (env.map Prod.fst) a = some b
  | false => env = [] ∧ b = a

def Values (subst : Bool) (env : Numbered) (xs ys : List Argument) : Prop :=
  match subst with
  | true => substituteList (env.map Prod.fst) xs = some ys
  | false => env = [] ∧ ys = xs

section Values

variable {subst : Bool} {env : Numbered}

private theorem value_nominal {d : DeclId} (h : Value subst env (.nominal d xs) b) :
    ∃ ys, Values subst env xs ys ∧ b = .nominal d ys := by
  cases subst with
  | true =>
    have h : substitute _ _ = _ := h
    rw [substitute] at h
    obtain ⟨ys, hy, eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ys, hy, eq.symm⟩
  | false => exact ⟨xs, ⟨h.1, rfl⟩, h.2⟩

private theorem value_function {r : DeclRef} (h : Value subst env (.function r xs) b) :
    ∃ ys, Values subst env xs ys ∧ b = .function r ys := by
  cases subst with
  | true =>
    have h : substitute _ _ = _ := h
    rw [substitute] at h
    obtain ⟨ys, hy, eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ys, hy, eq.symm⟩
  | false => exact ⟨xs, ⟨h.1, rfl⟩, h.2⟩

private theorem values_nil (h : Values subst env [] ys) : ys = [] := by
  cases subst with
  | true =>
    have h : substituteList _ _ = _ := h
    rw [substituteList] at h
    exact (Option.some.inj h).symm
  | false => exact h.2

private theorem values_cons (h : Values subst env (a :: xs) ys) :
    ∃ b bs, Value subst env a b ∧ Values subst env xs bs ∧ ys = b :: bs := by
  cases subst with
  | true => exact subst_cons h
  | false => exact ⟨a, xs, ⟨h.1, rfl⟩, ⟨h.1, rfl⟩, h.2⟩

private theorem actual_fst (env : Numbered) (k : Kind) (j : Nat) :
    actual (env.map Prod.fst) k j = ((env.filter fun x => x.1.kind == k)[j]?).map Prod.fst := by
  unfold actual
  rw [List.filter_map, List.getElem?_map]
  rfl

/-- A parameter's value is the vector's entry, or itself where nothing is
substituted. -/
private theorem value_param {p : Argument} {k : Kind} {j : Nat}
    (reads : ∀ xs, substitute xs p = actual xs k j) (h : Value subst env p b) :
    (∀ x, (env.filter fun x => x.1.kind == k)[j]? = some x → x ∈ env ∧ x.1 = b) ∧
      ((env.filter fun x => x.1.kind == k)[j]? = none → b = p) := by
  cases subst with
  | true =>
    have h : substitute _ _ = _ := h
    rw [reads, actual_fst] at h
    constructor
    · intro x hx
      rw [hx] at h
      exact ⟨(List.mem_filter.mp (List.mem_of_getElem? hx)).1, Option.some.inj h⟩
    · intro miss
      rw [miss] at h
      cases h
  | false =>
    obtain ⟨rfl, eq⟩ := h
    exact ⟨fun x hx => by simp at hx, fun _ => eq⟩

private theorem value_constant {c : CArg} (h : Value subst env (.constant c) b) :
    (subst = false → env = []) ∧ b = .constant (constValue subst env c) := by
  cases subst with
  | true =>
    have h : substitute _ _ = _ := h
    rw [substitute, constants_fst] at h
    exact ⟨fun e => (by cases e), (Option.some.inj h).symm⟩
  | false => exact ⟨fun _ => h.1, h.2⟩

private theorem value_plain {p : Argument} (reads : ∀ xs, substitute xs p = some p)
    (h : Value subst env p b) : b = p := by
  cases subst with
  | true =>
    have h : substitute _ _ = _ := h
    rw [reads] at h
    exact (Option.some.inj h).symm
  | false => exact h.2

end Values

mutual
theorem internArg_grown (subst : Bool) (env : Numbered) (a : Argument) (t : Table) :
    Grown t (internArg subst env a t).2 (nodes a) := by
  cases a with
  | typeParam | fnParam =>
    show Grown t _ 1
    rw [internArg]
    split
    · exact .refl t 1
    · exact intern_grown
  | constant c =>
    show Grown t _ (constNodes c)
    rw [internArg]
    exact internConst_grown subst env c t
  | nominal d xs | function d xs =>
    show Grown t _ (nodesList xs + 1)
    rw [internArg]
    exact (internList_grown subst env xs t).trans intern_grown
  | int | float | unit =>
    show Grown t _ 1
    rw [internArg]
    exact intern_grown

theorem internList_grown (subst : Bool) (env : Numbered) (xs : List Argument) (t : Table) :
    Grown t (internList subst env xs t).2 (nodesList xs) := by
  cases xs with
  | nil =>
    rw [internList]
    exact .refl t _
  | cons a xs =>
    show Grown t _ (nodes a + nodesList xs)
    rw [internList]
    exact (internArg_grown subst env a t).trans (internList_grown subst env xs _)
end

mutual
theorem internArg_spec {subst : Bool} {env : Numbered} (a : Argument) (t : Table) (b : Argument)
    (value : Value subst env a b) (sound : Sound t.rows) (numbers : Numbers t.rows env) :
    Sound (internArg subst env a t).2.rows ∧
      termAt (internArg subst env a t).2.rows (internArg subst env a t).1.2 =
        some (internArg subst env a t).1.1 ∧
      (internArg subst env a t).1.1 = b := by
  cases a with
  | typeParam j =>
    obtain ⟨hit, miss⟩ := value_param (k := .ty) (j := j) (fun xs => by rw [substitute]) value
    rw [internArg]
    split
    · rename_i x hx
      exact ⟨sound, numbers x (hit x hx).1, (hit x hx).2⟩
    · rename_i none
      obtain ⟨s, h⟩ := intern_spec (n := .atom (.typeParam j)) (a := .typeParam j) sound ⟨rfl, trivial⟩
      exact ⟨s, h, (miss none).symm⟩
  | fnParam j =>
    obtain ⟨hit, miss⟩ := value_param (k := .fn) (j := j) (fun xs => by rw [substitute]) value
    rw [internArg]
    split
    · rename_i x hx
      exact ⟨sound, numbers x (hit x hx).1, (hit x hx).2⟩
    · rename_i none
      obtain ⟨s, h⟩ := intern_spec (n := .atom (.fnParam j)) (a := .fnParam j) sound ⟨rfl, trivial⟩
      exact ⟨s, h, (miss none).symm⟩
  | constant c =>
    obtain ⟨keep, eq⟩ := value_constant value
    rw [internArg]
    obtain ⟨s, h, v⟩ := internConst_spec keep c t sound numbers
    exact ⟨s, h, by rw [eq, ← v]⟩
  | nominal d xs =>
    obtain ⟨ys, values, rfl⟩ := value_nominal value
    obtain ⟨sl, named, eq⟩ := internList_spec xs t ys values sound numbers
    rw [internArg]
    obtain ⟨s, h⟩ := intern_spec (n := .nominal d _) (a := .nominal d _) sl ⟨_, rfl, named⟩
    exact ⟨s, h, congrArg (Argument.nominal d) eq⟩
  | function d xs =>
    obtain ⟨ys, values, rfl⟩ := value_function value
    obtain ⟨sl, named, eq⟩ := internList_spec xs t ys values sound numbers
    rw [internArg]
    obtain ⟨s, h⟩ := intern_spec (n := .function d _) (a := .function d _) sl ⟨_, rfl, named⟩
    exact ⟨s, h, congrArg (Argument.function d) eq⟩
  | int n g =>
    rw [internArg]
    obtain ⟨s, h⟩ := intern_spec (n := .atom (.int n g)) (a := .int n g) sound ⟨rfl, trivial⟩
    exact ⟨s, h, (value_plain (fun xs => by simp [substitute]) value).symm⟩
  | float n =>
    rw [internArg]
    obtain ⟨s, h⟩ := intern_spec (n := .atom (.float n)) (a := .float n) sound ⟨rfl, trivial⟩
    exact ⟨s, h, (value_plain (fun xs => by simp [substitute]) value).symm⟩
  | unit =>
    rw [internArg]
    obtain ⟨s, h⟩ := intern_spec (n := .atom .unit) (a := .unit) sound ⟨rfl, trivial⟩
    exact ⟨s, h, (value_plain (fun xs => by simp [substitute]) value).symm⟩

theorem internList_spec {subst : Bool} {env : Numbered} (xs : List Argument) (t : Table)
    (ys : List Argument) (values : Values subst env xs ys) (sound : Sound t.rows)
    (numbers : Numbers t.rows env) :
    Sound (internList subst env xs t).2.rows ∧
      Named (internList subst env xs t).2.rows ((internList subst env xs t).1.map Prod.snd)
        ((internList subst env xs t).1.map Prod.fst) ∧
      (internList subst env xs t).1.map Prod.fst = ys := by
  cases xs with
  | nil =>
    rw [internList, values_nil values]
    exact ⟨sound, rfl, rfl⟩
  | cons a xs =>
    obtain ⟨b, bs, value, rest, rfl⟩ := values_cons values
    obtain ⟨sa, ta, va⟩ := internArg_spec a t b value sound numbers
    obtain ⟨l, more⟩ := (internArg_grown subst env a t).rows
    obtain ⟨sl, named, vl⟩ := internList_spec xs (internArg subst env a t).2 bs rest sa
      (by rw [more]; exact numbers.append l)
    obtain ⟨l', more'⟩ := (internList_grown subst env xs (internArg subst env a t).2).rows
    have ta' := termAt_append l' ta
    rw [← more'] at ta'
    rw [internList]
    dsimp only
    refine ⟨sl, ?_, ?_⟩
    · unfold Named at named ⊢
      simp only [List.map_cons]
      rw [ta', named]
    · simp only [List.map_cons]
      rw [va, vl]
end

end Kernel.L3.ExpansionLimit
