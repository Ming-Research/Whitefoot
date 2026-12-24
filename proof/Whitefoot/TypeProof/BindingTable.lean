import Whitefoot.TypeProof.FullArguments

/-! # The binding application cache

A table of successful applications grows one declaration step at a time.
Its fixed point describes the result independently of which declarations
the checker has already visited. The checker itself only reads on demand.
-/

namespace Kernel.L3.BindingProjection

open Modules (DeclRef DeclView Site TyW)

abbrev Memo := List (BindingKey × List TArg)
abbrev Reader := DeclRef → DeclView → ItemElab (List TArg)
abbrev Table := BindingKey → Option (List TArg)

variable {α β : Type} {R : Memo → Memo → Prop}

/-- Keep the complete result (including any remaining tokens) and
relate the output memos whenever the first computation succeeds. -/
def Sim (R : Memo → Memo → Prop) (a b : ItemElab α) : Prop :=
  ∀ {l r}, R l r → ∀ {x l'}, a.run l = .ok (x, l') →
    ∃ r', b.run r = .ok (x, r') ∧ R l' r'

private theorem ret (x : α) : Sim R (pure x) (pure x) := by
  intro l r rel y m h
  change (Except.ok (x, l) : Except (Option Modules.Rejection) _) = .ok (y, m) at h
  cases h
  exact ⟨r, rfl, rel⟩

private theorem fail {b : ItemElab α} (e : Option Modules.Rejection) :
    Sim R (throw e) b := by
  intro _ _ _ _ _ h
  cases h

private theorem bind {a b : ItemElab α} {f g : α → ItemElab β}
    (first : Sim R a b) (next : ∀ x, Sim R (f x) (g x)) :
    Sim R (a >>= f) (b >>= g) := by
  intro l r rel y m ok
  rw [StateT.run_bind] at ok
  cases ha : a.run l with
  | error => rw [ha] at ok; cases ok
  | ok v =>
    obtain ⟨x, l'⟩ := v
    rw [ha] at ok
    obtain ⟨r', hb, rel'⟩ := first rel ha
    obtain ⟨n, done, valid⟩ := next x rel' ok
    exact ⟨n, by rw [StateT.run_bind, hb]; exact done, valid⟩

theorem items {a b : Reader} (child : ∀ r d, Sim R (a r d) (b r d))
    (sc : NameScope) (pt : Point) (s : Site) (inside : Bool) (fuel n : Nat) (w : TyW) :
    Sim R (shapeItems a sc pt s inside fuel n w) (shapeItems b sc pt s inside fuel n w) := by
  induction fuel generalizing inside n w with
  | zero =>
    cases n
    · exact ret _
    · exact fail _
  | succ fuel ih =>
    cases n with
    | zero => exact ret _
    | succ n =>
      cases w with
      | nil => exact fail _
      | cons tok rest =>
        rw [shapeItems.eq_def a, shapeItems.eq_def b]
        cases tok with
        | const c =>
          dsimp only
          cases elabConst sc pt s c with
          | error e => intro _ _ _ _ _ h; cases h
          | ok x =>
            apply bind (ret x)
            intro y
            apply bind (ih _ _ _)
            rintro ⟨more, r⟩
            exact ret _
        | prim kw =>
          dsimp only
          cases primTy kw
          · exact fail _
          · apply bind (ih _ _ _)
            rintro ⟨more, r⟩
            exact ret _
        | run =>
          dsimp only
          apply bind (ih _ _ _)
          rintro ⟨es, r⟩
          apply bind (ih _ _ _)
          rintro ⟨more, t⟩
          dsimp only
          split
          · exact ret _
          · exact fail _
        | fnArg q k =>
          dsimp only
          split
          · split
            · exact ih _ _ _
            · exact fail _
          · exact fail _
        | name q k =>
          dsimp only
          split
          · split
            · exact fail _
            · apply bind (child _ _)
              intro xs
              apply bind (ih _ _ _)
              rintro ⟨more, r⟩
              exact ret _
          · split
            · split
              · exact fail _
              · apply bind (ih _ _ _)
                rintro ⟨more, r⟩
                exact ret _
            · exact fail _
          · split
            · exact fail _
            · apply bind (ih _ _ _)
              rintro ⟨as, r⟩
              apply bind (ih _ _ _)
              rintro ⟨more, t⟩
              exact ret _

/-- A binding use leaves reports to the written arguments. Suppressing
the report preserves exactly the successful values and final memos. -/
theorem use_ok {a : ItemElab α} {m m' : Memo} {x : α} :
    (tryCatch a (fun _ => throw none)).run m = .ok (x, m') ↔ a.run m = .ok (x, m') := by
  change Except.tryCatch (a.run m) (fun _ => .error none) = _ ↔ _
  cases a.run m <;> simp [Except.tryCatch]

private theorem at_use {a b : ItemElab α} (h : Sim R a b) :
    Sim R (tryCatch a (fun _ => throw none)) (tryCatch b (fun _ => throw none)) := by
  intro l r rel x l' ok
  obtain ⟨r', out, next⟩ := h rel (use_ok.mp ok)
  exact ⟨r', use_ok.mpr out, next⟩

theorem step_sim {a b : NameScope → Reader} {sc : NameScope} {r : DeclRef} {d : DeclView}
    (child : ∀ src, scopeOf sc r d = some src → ∀ u v, Sim R (a src u v) (b src u v)) :
    Sim R (bindingShapeStep a sc r d) (bindingShapeStep b sc r d) := by
  unfold bindingShapeStep
  cases loc : scopeOf sc r d with
  | none => exact fail _
  | some src =>
    dsimp only
    split
    · split
      · split
        · exact fail _
        · apply bind (at_use (items (child src loc) _ _ _ _ _ _ _))
          rintro ⟨xs, tail⟩
          dsimp only
          split
          · exact fail _
          · exact ret _
      · exact fail _
    · exact fail _

/-! ## Iteration on the finite cover -/

def read (t : Table) (r : DeclRef) (b : DeclView) : ItemElab (List TArg) :=
  match t ⟨r, b⟩ with
  | some xs => pure xs
  | none => throw none

theorem read_ok {t : Table} {r : DeclRef} {b : DeclView} {xs : List TArg} {m m' : Memo} :
    (read t r b).run m = .ok (xs, m') ↔ t ⟨r, b⟩ = some xs ∧ m = m' := by
  unfold read
  cases t ⟨r, b⟩ with
  | none =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | some ys =>
    change (Except.ok (ys, m) : Except (Option Modules.Rejection) _) = .ok (xs, m') ↔ _
    simp

def step (sc : NameScope) (t : Table) (k : BindingKey) : Option (List TArg) :=
  ((bindingShapeStep (fun _ => read t) sc k.ref k.decl).run []).toOption.map Prod.fst

theorem step_ok {sc : NameScope} {t : Table} {k : BindingKey} {xs : List TArg} :
    step sc t k = some xs ↔
    ∃ m, (bindingShapeStep (fun _ => read t) sc k.ref k.decl).run [] = .ok (xs, m) := by
  unfold step
  cases (bindingShapeStep (fun _ => read t) sc k.ref k.decl).run [] with
  | error => simp [Except.toOption]
  | ok pair => cases pair; simp [Except.toOption, eq_comm]

def table (sc : NameScope) : Nat → Table
  | 0 => fun _ => none
  | n + 1 => step sc (table sc n)

def Extends (x y : Table) : Prop := ∀ k xs, x k = some xs → y k = some xs

private theorem mono (sc : NameScope) {a b : Table} (sub : Extends a b) :
    Extends (step sc a) (step sc b) := by
  intro k xs h
  obtain ⟨m, ok⟩ := step_ok.mp h
  have sim : Sim (fun _ _ => True)
      (bindingShapeStep (fun _ => read a) sc k.ref k.decl)
      (bindingShapeStep (fun _ => read b) sc k.ref k.decl) := by
    apply step_sim
    intro src loc u v l r _ ys l' get
    exact ⟨r, read_ok.mpr ⟨sub _ _ (read_ok.mp get).1, rfl⟩, trivial⟩
  obtain ⟨m', done, _⟩ := sim (r := []) trivial ok
  exact step_ok.mpr ⟨m', done⟩

private theorem grows (sc : NameScope) (n : Nat) : Extends (table sc n) (table sc (n + 1)) := by
  induction n with
  | zero => intro k xs h; cases h
  | succ n ih => exact mono sc ih

private theorem covered {sc : NameScope} {t : Table} {k : BindingKey} {xs : List TArg}
    (h : step sc t k = some xs) : k ∈ FullArguments.bindingKeys sc.p := by
  cases loc : scopeOf sc k.ref k.decl with
  | none =>
    obtain ⟨m, ok⟩ := step_ok.mp h
    rw [bindingShapeStep, loc] at ok
    cases ok
  | some src => exact FullArguments.bindingKeys_mem loc

private def count (t : Table) (ks : List BindingKey) :=
  (ks.filter fun k => (t k).isSome).length

private theorem count_le {a b : Table} (sub : Extends a b) (ks : List BindingKey) :
    count a ks ≤ count b ks := by
  unfold count
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    cases h : a k with
    | none => cases e : b k <;> simp [h, e] <;> omega
    | some xs => simp [h, sub k xs h, ih]

private theorem count_lt {a b : Table} (sub : Extends a b) {k : BindingKey}
    (miss : a k = none) {xs : List TArg} (hit : b k = some xs)
    {ks : List BindingKey} (mem : k ∈ ks) : count a ks < count b ks := by
  induction ks with
  | nil => contradiction
  | cons j js ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · have le := count_le sub js
      unfold count at le ⊢
      simp [miss, hit]
      omega
    · have lt := ih tail
      unfold count at lt ⊢
      cases h : a j with
      | none => cases e : b j <;> simp [h, e] <;> omega
      | some ys => simp [h, sub j ys h, lt]

/-- Whenever two adjacent rounds differ, some previously absent key is
now present. Counting positions suffices even if the cover has repeats. -/
private theorem strict (sc : NameScope) (n : Nat) (diff : table sc n ≠ table sc (n + 1)) :
    count (table sc n) (FullArguments.bindingKeys sc.p) <
      count (table sc (n + 1)) (FullArguments.bindingKeys sc.p) := by
  have witness : ∃ k, table sc n k ≠ table sc (n + 1) k := by
    apply Classical.byContradiction
    intro no
    exact diff (funext fun k => Classical.byContradiction fun ne => no ⟨k, ne⟩)
  obtain ⟨k, ne⟩ := witness
  have sub := grows sc n
  cases old : table sc n k with
  | some ys => exact (ne (old.trans (sub _ _ old).symm)).elim
  | none =>
    cases new : table sc (n + 1) k with
    | none => exact (ne (old.trans new.symm)).elim
    | some xs => exact count_lt sub old new (covered new)

def stable (sc : NameScope) : Table := table sc (FullArguments.bound sc.p)

theorem fixed (sc : NameScope) : stable sc = step sc (stable sc) := by
  have growth (n : Nat) (diff : table sc n ≠ table sc (n + 1)) :
      n < count (table sc (n + 1)) (FullArguments.bindingKeys sc.p) := by
    have inc := strict sc n diff
    induction n with
    | zero => omega
    | succ n ih =>
      have prev : table sc n ≠ table sc (n + 1) :=
        fun eq => diff (congrArg (step sc) eq)
      have := ih prev (strict sc n prev)
      omega
  apply Classical.byContradiction
  intro ne
  have tooMany := growth (FullArguments.bound sc.p) ne
  have limit : count (table sc (FullArguments.bound sc.p + 1)) (FullArguments.bindingKeys sc.p) ≤
      FullArguments.bound sc.p :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (FullArguments.bindingKeys_length sc.p))
  exact Nat.not_lt_of_ge limit tooMany

/-! ## Relating successful reads to the fixed point -/

variable {sc src : NameScope} {u : DeclRef} {v : DeclView}

private theorem table_scope (loc : scopeOf sc u v = some src) (n : Nat) :
    table src n = table sc n := by
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  induction n with
  | zero => rfl
  | succ n ih => rw [table, ih, table]; rfl

theorem stable_scope (loc : scopeOf sc u v = some src) : stable src = stable sc := by
  have eq : src.p = sc.p := by
    obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    rfl
  rw [stable, eq, table_scope loc, stable]

private theorem contained (sc : NameScope) (n : Nat) : Extends (table sc n) (stable sc) := by
  induction n with
  | zero => intro k xs h; cases h
  | succ n ih =>
    rw [fixed sc]
    exact mono sc ih

def Valid (sc : NameScope) (m : Memo) : Prop :=
  ∀ k xs, m.lookup k = some xs → stable sc k = some xs

theorem empty (sc : NameScope) : Valid sc [] := by intro k xs h; cases h

private theorem publish {m : Memo} {k : BindingKey} {xs : List TArg}
    (valid : Valid sc m) (ok : stable sc k = some xs) : Valid sc ((k, xs) :: m) := by
  intro j ys get
  rw [List.lookup_cons] at get
  cases eq : j == k with
  | false => rw [eq] at get; exact valid _ _ get
  | true =>
    rw [eq] at get
    cases get
    rw [eq_of_beq eq]
    exact ok

theorem split_run {α β : Type} {m m' : Memo}
    {a : ItemElab α} {b : α → ItemElab β} {y : β}
    (ok : (a >>= b).run m = .ok (y, m')) :
    ∃ x mid, a.run m = .ok (x, mid) ∧ (b x).run mid = .ok (y, m') := by
  rw [StateT.run_bind] at ok
  cases h : a.run m with
  | error => rw [h] at ok; cases ok
  | ok pair => rw [h] at ok; exact ⟨pair.1, pair.2, rfl, ok⟩

theorem execute (n : Nat) (sc : NameScope) (u : DeclRef) (v : DeclView) (m : Memo) :
    (bindingShapes (n + 1) sc u v).run m =
      match m.lookup (BindingKey.mk u v) with
      | some xs => .ok (xs, m)
      | none => (bindingShapeStep (bindingShapes n) sc u v).run m >>= fun result =>
        .ok (result.1, (⟨u, v⟩, result.1) :: result.2) := by
  rw [bindingShapes, StateT.run_bind]
  simp only [StateT.run_get, pure_bind]
  cases m.lookup (BindingKey.mk u v) <;> rfl

/-- A hit can succeed at less depth than a fresh computation needs.
Every such success belongs to the fixed point. -/
theorem sound (n : Nat) (sc : NameScope) (u : DeclRef) (v : DeclView) :
    Sim (fun m _ => Valid sc m) (bindingShapes n sc u v) (read (stable sc) u v) := by
  induction n generalizing sc u v with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    intro l r valid xs m ok
    rw [execute] at ok
    cases hit : l.lookup (BindingKey.mk u v) with
    | some ys =>
      rw [hit] at ok
      cases ok
      exact ⟨r, read_ok.mpr ⟨valid _ _ hit, rfl⟩, valid⟩
    | none =>
      rw [hit] at ok
      have sim : Sim (fun m _ => Valid sc m)
          (bindingShapeStep (bindingShapes n) sc u v)
          (bindingShapeStep (fun _ => read (stable sc)) sc u v) := by
        apply step_sim
        intro src loc j d a b rel ys a' ok
        simp only [Valid, ← stable_scope loc] at rel ⊢
        exact ih src j d rel ok
      cases run : (bindingShapeStep (bindingShapes n) sc u v).run l with
      | error => rw [run] at ok; cases ok
      | ok pair =>
        obtain ⟨ys, l'⟩ := pair
        rw [run] at ok
        cases ok
        obtain ⟨r', done, next⟩ := sim (r := []) valid run
        have stored : stable sc ⟨u, v⟩ = some ys := by
          rw [fixed sc]
          exact step_ok.mpr ⟨r', done⟩
        exact ⟨r, read_ok.mpr ⟨stored, rfl⟩, publish next stored⟩

/-- Conversely, a result already computed in round n is available to
the checker with depth n, from any memo consistent with the fixed point. -/
theorem complete (n : Nat) (sc : NameScope) (u : DeclRef) (v : DeclView) :
    Sim (fun _ m => Valid sc m) (read (table sc n) u v) (bindingShapes n sc u v) := by
  induction n generalizing sc u v with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    intro l r valid xs m ok
    have hit := (read_ok.mp ok).1
    have stored := contained sc (n + 1) _ _ hit
    rw [execute]
    cases found : r.lookup (BindingKey.mk u v) with
    | some ys =>
      have eq := Option.some.inj ((valid _ _ found).symm.trans stored)
      subst ys
      exact ⟨r, rfl, valid⟩
    | none =>
      obtain ⟨m', done⟩ := step_ok.mp hit
      have sim : Sim (fun _ m => Valid sc m)
          (bindingShapeStep (fun _ => read (table sc n)) sc u v)
          (bindingShapeStep (bindingShapes n) sc u v) := by
        apply step_sim
        intro src loc j d a b rel ys a' ok
        simp only [Valid, ← stable_scope loc] at rel ⊢
        rw [← table_scope loc] at ok
        exact ih src j d rel ok
      obtain ⟨r', run, next⟩ := sim valid done
      exact ⟨(⟨u, v⟩, xs) :: r', by rw [run]; rfl, publish next stored⟩

theorem binding_ok {xs : List TArg} (hit : stable sc ⟨u, v⟩ = some xs) :
    ∃ m, (bindingShapes (FullArguments.bound sc.p) sc u v).run [] = .ok (xs, m) := by
  have ok : (read (stable sc) u v).run [] = .ok (xs, []) := read_ok.mpr ⟨hit, rfl⟩
  obtain ⟨m, done, _⟩ := complete (FullArguments.bound sc.p) sc u v (empty sc) ok
  exact ⟨m, done⟩

/-- An indexed entry's value is one of the list's. -/
theorem mem_of_indexed {α : Type} {xs : List α} {k : Nat} {a : α} (h : (k, a) ∈ Modules.indexed xs) :
    a ∈ xs :=
  (List.of_mem_zip h).2

/-- Every list of a complete option list stands as a success among the
results it collects. -/
theorem mapM_toOption {ε α : Type} : ∀ {rs : List (Except ε α)} {gs : List α},
    rs.mapM Except.toOption = some gs → ∀ g ∈ gs, Except.ok g ∈ rs
  | [], gs, h, g, hg => by
    rw [List.mapM_nil] at h
    cases h
    cases hg
  | r :: rs, gs, h, g, hg => by
    rw [List.mapM_cons] at h
    cases r with
    | error e => first | cases h | simp [Except.toOption] at h
    | ok a =>
      cases hr : rs.mapM Except.toOption with
      | none => rw [hr] at h; first | cases h | simp [Except.toOption] at h
      | some bs =>
        rw [hr] at h
        cases h
        rcases List.mem_cons.mp hg with rfl | hg
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mapM_toOption hr g hg)

end Kernel.L3.BindingProjection
