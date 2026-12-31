module

public import Whitefoot.BindingKeys
public import Whitefoot.TypeProof.BindingTable

/-! # Depths past which the declaration readers read nothing new

A reader whose depth counts the declarations it has yet to visit stops
changing once its depth passes the number of keys it can visit: a deeper
read either repeats a key, and then reads nothing at any depth, or visits
keys a shallower read already visited. A check given less of the program
reads at a different depth, so this lets its reads be compared with the
whole program's at one depth. -/

@[expose] public section


namespace Kernel.L3.ExpansionFuel

open Modules (DeclRef DeclView)

/-! ## A chain of reads, each fixed by its key -/

section Chain

variable {K V : Type}

/-- The key `j` steps along a chain whose step from a key is `next`. -/
def iter (next : K → Option K) : Nat → K → Option K
  | 0, k => some k
  | j + 1, k => (next k).bind (iter next j)

theorem iter_add (next : K → Option K) (a b : Nat) (k : K) :
    iter next (a + b) k = (iter next a k).bind (iter next b) := by
  induction a generalizing k with
  | zero =>
    show iter next (0 + b) k = iter next b k
    rw [Nat.zero_add]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [iter]
    cases next k with
    | none => rfl
    | some k' => exact ih k'

theorem iter_one (next : K → Option K) (k : K) : iter next 1 k = next k := by
  show (next k).bind (iter next 0) = next k
  cases next k <;> rfl

theorem iter_some (next : K → Option K) {a b : Nat} {k : K} (le : a ≤ b)
    (h : (iter next b k).isSome) : (iter next a k).isSome := by
  rw [← Nat.add_sub_of_le le, iter_add] at h
  cases e : iter next a k with
  | none => simp [e] at h
  | some _ => rfl

/-- A reader that reads at most one key further at each depth, and reads
nothing where that key's read gives nothing. -/
structure Steps (next : K → Option K) (val : Nat → K → Option V) : Prop where
  zero : ∀ k, val 0 k = none
  stop : ∀ k, next k = none → ∀ n m, val (n + 1) k = val (m + 1) k
  step : ∀ k k', next k = some k' →
    ∃ g : Option V → Option V, g none = none ∧ ∀ n, val (n + 1) k = g (val n k')

variable {next : K → Option K} {val : Nat → K → Option V}

theorem Steps.along (h : Steps next val) :
    ∀ j k y, iter next j k = some y → ∀ m, val m y = none → val (m + j) k = none := by
  intro j
  induction j with
  | zero =>
    intro k y e m v
    simp only [iter, Option.some.injEq] at e
    subst e
    exact v
  | succ j ih =>
    intro k y e m v
    simp only [iter] at e
    cases hn : next k with
    | none => simp [hn] at e
    | some k' =>
      rw [hn] at e
      obtain ⟨g, gn, gv⟩ := h.step k k' hn
      rw [← Nat.add_assoc, gv, ih k' y e m v, gn]

/-- A key the chain returns to reads nothing at any depth. -/
theorem Steps.cycle (h : Steps next val) {y : K} {p : Nat} (pos : 0 < p)
    (loop : iter next p y = some y) : ∀ m, val m y = none := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m < p
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
        (iter_some next (k := y) (Nat.le_of_lt small) (by simp [loop]))
      have := h.along m y z hz 0 (h.zero z)
      rwa [Nat.zero_add] at this
    · have e : m = m - p + p := by omega
      rw [e]
      exact h.along p y y loop (m - p) (ih (m - p) (by omega))

/-- A chain that reaches one key twice reads nothing at any depth. -/
theorem Steps.repeats (h : Steps next val) {k y : K} {a b : Nat} (lt : a < b)
    (ha : iter next a k = some y) (hb : iter next b k = some y) : ∀ m, val m k = none := by
  have loop : iter next (b - a) y = some y := by
    rw [← Nat.add_sub_of_le (Nat.le_of_lt lt), iter_add, ha] at hb
    exact hb
  have cyc := h.cycle (by omega) loop
  intro m
  by_cases le : a ≤ m
  · rw [← Nat.sub_add_cancel le]
    exact h.along a k y ha (m - a) (cyc _)
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
      (iter_some next (k := k) (show m ≤ a by omega) (by simp [ha]))
    have := h.along m k z hz 0 (h.zero z)
    rwa [Nat.zero_add] at this

/-- A read one step deeper that differs reached every key on the way. -/
theorem Steps.moves (h : Steps next val) :
    ∀ n k, val (n + 1) k ≠ val n k → (iter next n k).isSome := by
  intro n
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k ne
    cases hn : next k with
    | none => exact absurd (h.stop k hn (n + 1) n) ne
    | some k' =>
      obtain ⟨g, _, gv⟩ := h.step k k' hn
      rw [gv (n + 1), gv n] at ne
      have := ih k' (fun e => ne (by rw [e]))
      simp only [iter, hn]
      exact this

private theorem nodup_map {f : Nat → K} {l : List Nat}
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (nd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun x hx y hy => inj x (List.mem_cons.mpr (.inr hx)) y
      (List.mem_cons.mpr (.inr hy))) nd.2⟩
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
    have := inj x (List.mem_cons.mpr (.inr hx)) a (List.mem_cons.mpr (.inl rfl)) hfx
    subst this
    exact nd.1 hx

/-- Past the number of keys a step can leave, a deeper read reads the same. -/
theorem Steps.stable (h : Steps next val) {ks : List K}
    (live : ∀ k k', next k = some k' → k ∈ ks) {n : Nat} (big : ks.length < n) (k : K) :
    val (n + 1) k = val n k := by
  refine Classical.byContradiction fun ne => ?_
  have reach := h.moves n k ne
  have at_ : ∀ j, j ≤ n → iter next j k = some ((iter next j k).getD k) := by
    intro j le
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (iter_some next le reach)
    simp [hz]
  have twice : ∀ {a b}, a < b → b ≤ n → (iter next a k).getD k = (iter next b k).getD k → False := by
    intro a b lt le e
    have all := h.repeats lt (at_ a (by omega)) (by rw [at_ b le, ← e])
    exact ne ((all _).trans (all _).symm)
  have mem : ∀ j ∈ List.range n, (iter next j k).getD k ∈ ks := by
    intro j hj
    have lt := List.mem_range.mp hj
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (iter_some next (show j + 1 ≤ n by omega) reach)
    have e := iter_add next j 1 k
    rw [hz, at_ j (by omega)] at e
    exact live _ z ((iter_one next _).symm.trans e.symm)
  have nd : ((List.range n).map fun j => (iter next j k).getD k).Nodup := by
    apply nodup_map _ List.nodup_range
    intro a ha b hb e
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    rcases Nat.lt_trichotomy a b with lt | eq | gt
    · exact (twice lt (by omega) e).elim
    · exact eq
    · exact (twice gt (by omega) e.symm).elim
  have sub : ((List.range n).map fun j => (iter next j k).getD k) ⊆ ks := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact mem j hj
  have := nd.length_le_of_subset sub
  rw [List.length_map, List.length_range] at this
  omega

/-- A sequence that stops changing past `B` keeps its value at `B + 1`. -/
theorem fuel_settles {f : Nat → V} {B : Nat} (h : ∀ n, B < n → f (n + 1) = f n) :
    ∀ n, B < n → f n = f (B + 1) := by
  intro n big
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : B < n
    · rw [h n e, ih e]
    · have : n = B := by omega
      subst this
      rfl

end Chain

/-! ## CONST-2's chain of named consts -/

/-- The const whose value CONST-2 reads next for `k`'s: the one the name
that is `k`'s value finds. -/
def constNext (sc : NameScope) (k : BindingKey) : Option BindingKey :=
  match k.decl.kind == .constDecl, writtenIntTy k.decl.constTy, scopeOf sc k.ref k.decl with
  | true, some _, some dsc =>
    match k.decl.cvalue with
    | [.ident x] =>
      match Kernel.lookup dsc (cvalueIdentUse x k.decl.site) with
      | .ok (.target (.decl r d) _) => some ⟨r, d⟩
      | _ => none
    | _ => none
  | _, _, _ => none

private theorem const_next {sc : NameScope} {k k' : BindingKey} (h : constNext sc k = some k') :
    ∃ t dsc x cls, (k.decl.kind == .constDecl) = true ∧ writtenIntTy k.decl.constTy = some t ∧
      scopeOf sc k.ref k.decl = some dsc ∧ k.decl.cvalue = [.ident x] ∧
      Kernel.lookup dsc (cvalueIdentUse x k.decl.site) = .ok (.target (.decl k'.ref k'.decl) cls) := by
  unfold constNext at h
  split at h
  · rename_i t dsc hk ht hs
    split at h
    · rename_i x hv
      split at h
      · rename_i r d cls hl
        cases h
        exact ⟨t, dsc, x, cls, hk, ht, hs, hv, hl⟩
      · cases h
    · cases h
  · cases h

private theorem const_stop {sc : NameScope} {k : BindingKey} (h : constNext sc k = none) (n m : Nat) :
    namedConstValue sc (n + 1) k.ref k.decl = namedConstValue sc (m + 1) k.ref k.decl := by
  simp only [namedConstValue]
  split
  · rename_i t dsc hk ht hs
    split
    · rfl
    · rename_i x hv
      split
      · rename_i r d cls hl
        simp [constNext, hk, ht, hs, hv, hl] at h
      · rfl
    · rfl
  · rfl

private theorem const_step {sc : NameScope} {k k' : BindingKey} (h : constNext sc k = some k') :
    ∃ g : Option Owned → Option Owned, g none = none ∧
      ∀ n, namedConstValue sc (n + 1) k.ref k.decl = g (namedConstValue sc n k'.ref k'.decl) := by
  obtain ⟨t, dsc, x, cls, hk, ht, hs, hv, hl⟩ := const_next h
  refine ⟨fun o => (writtenIntTy k'.decl.constTy).bind fun t' => o.bind fun v =>
    (evalCV ⟨[]⟩ [(x, t', v)] (.ident x) t).toOption, ?_, fun n => ?_⟩
  · cases writtenIntTy k'.decl.constTy <;> rfl
  · simp only [namedConstValue, hk, ht, hs, hv, hl]

theorem constSteps (sc : NameScope) :
    Steps (constNext sc) (fun n (k : BindingKey) => namedConstValue sc n k.ref k.decl) where
  zero _ := rfl
  stop _ h n m := const_stop h n m
  step _ _ h := const_step h

/-- Every const a chain steps from has a scope of its own, so it is one
of the program's binding keys. -/
theorem constLive (sc : NameScope) :
    ∀ k k', constNext sc k = some k' → k ∈ FullArguments.bindingKeys sc.p := by
  intro k k' h
  obtain ⟨_, _, _, _, _, _, hs, _, _⟩ := const_next h
  exact FullArguments.bindingKeys_mem hs

/-- CONST-2's value of a named const at any depth past the program's
bound is its value at the depth `namedConstInt` reads. -/
theorem const_settled (sc : NameScope) {n : Nat} (big : FullArguments.bound sc.p < n)
    (r : DeclRef) (d : DeclView) :
    namedConstValue sc n r d = namedConstValue sc (FullArguments.bound sc.p + 1) r d :=
  fuel_settles (f := fun n => namedConstValue sc n r d)
    (fun n big => (constSteps sc).stable (constLive sc)
      (by rw [FullArguments.bindingKeys_length]; exact big) ⟨r, d⟩) n big

/-! ## The binding application reader

A read of a binding's application either finds a result of the fixed
point or computes one, which the fixed point then holds
(`BindingProjection.sound`, `complete`). Neither depends on the depth
once it reaches the program's bound, and a failed read carries no
report, so from a memo of the fixed point the reads past the bound give
the same result. -/

section Items

open BindingProjection (Memo Reader Sim Valid)

variable {α β : Type}

/-- A computation that fails only without a report. -/
def Quiet (x : ItemElab α) : Prop := ∀ l e, x.run l = .error e → e = none

theorem Quiet.fails : Quiet (throw (none : Option Modules.Rejection) : ItemElab α) := by
  intro l e h
  cases h <;> rfl

theorem Quiet.ret (x : α) : Quiet (pure x : ItemElab α) := by
  intro l e h
  cases h

theorem Quiet.bind {a : ItemElab α} {f : α → ItemElab β} (ha : Quiet a) (hf : ∀ x, Quiet (f x)) :
    Quiet (a >>= f) := by
  intro l e h
  rw [StateT.run_bind] at h
  cases ra : a.run l with
  | error e' =>
    rw [ra] at h
    cases h
    exact ha l _ ra
  | ok v =>
    obtain ⟨x, l'⟩ := v
    rw [ra] at h
    exact hf x l' e h

theorem Quiet.caught (a : ItemElab α) : Quiet (tryCatch a (fun _ => throw none)) := by
  intro l e h
  change Except.tryCatch (a.run l) (fun _ => .error none) = _ at h
  cases ra : a.run l with
  | error => rw [ra] at h; cases h <;> rfl
  | ok => rw [ra] at h; cases h

theorem step_quiet (read : NameScope → Reader) (sc : NameScope) (r : DeclRef) (d : DeclView) :
    Quiet (bindingShapeStep read sc r d) := by
  unfold bindingShapeStep
  cases scopeOf sc r d with
  | none => exact Quiet.fails
  | some src =>
    dsimp only
    split
    · split
      · split
        · exact Quiet.fails
        · apply Quiet.bind (Quiet.caught _)
          rintro ⟨xs, tail⟩
          dsimp only
          split
          · exact Quiet.fails
          · exact Quiet.ret _
      · exact Quiet.fails
    · exact Quiet.fails

/-- A failed read of a binding's application carries no report. -/
theorem items_quiet (n : Nat) (sc : NameScope) (u : DeclRef) (v : DeclView) :
    Quiet (bindingShapes n sc u v) := by
  cases n with
  | zero => intro l e h; cases h <;> rfl
  | succ n =>
    intro l e h
    rw [BindingProjection.execute] at h
    cases hit : l.lookup (BindingKey.mk u v) with
    | some xs => rw [hit] at h; cases h
    | none =>
      rw [hit] at h
      cases run : (bindingShapeStep (bindingShapes n) sc u v).run l with
      | error e' =>
        rw [run] at h
        cases h
        exact step_quiet _ sc u v l _ run
      | ok pair => rw [run] at h; cases h

/-- A read that succeeds succeeds the same way at every greater depth. -/
theorem items_mono (n : Nat) : ∀ e sc u v,
    Sim (fun a b => a = b) (bindingShapes n sc u v) (bindingShapes (n + e) sc u v) := by
  induction n with
  | zero => intro e sc u v l r _ xs m h; cases h
  | succ n ih =>
    intro e sc u v l r rel xs m ok
    have same : l = r := rel
    subst same
    rw [BindingProjection.execute] at ok
    rw [show n + 1 + e = (n + e) + 1 by omega, BindingProjection.execute]
    cases hit : l.lookup (BindingKey.mk u v) with
    | some ys =>
      rw [hit] at ok
      cases ok
      exact ⟨l, rfl, rfl⟩
    | none =>
      rw [hit] at ok
      have sim : Sim (fun a b => a = b) (bindingShapeStep (bindingShapes n) sc u v)
          (bindingShapeStep (bindingShapes (n + e)) sc u v) :=
        BindingProjection.step_sim fun src _ j d => ih e src j d
      cases run : (bindingShapeStep (bindingShapes n) sc u v).run l with
      | error => rw [run] at ok; cases ok
      | ok pair =>
        obtain ⟨ys, l'⟩ := pair
        rw [run] at ok
        cases ok
        obtain ⟨r', done, eq⟩ := sim (l := l) (r := l) rfl run
        have same : l' = r' := eq
        subst same
        exact ⟨(⟨u, v⟩, ys) :: l', by rw [done]; try rfl, rfl⟩

/-- From a memo of the fixed point, a read past the program's bound reads
what the read at the bound reads. -/
theorem items_settle {sc : NameScope} {n : Nat} (big : FullArguments.bound sc.p ≤ n)
    (u : DeclRef) (v : DeclView) {l : Memo} (valid : Valid sc l) :
    (bindingShapes n sc u v).run l = (bindingShapes (FullArguments.bound sc.p) sc u v).run l := by
  cases hb : (bindingShapes (FullArguments.bound sc.p) sc u v).run l with
  | ok pair =>
    obtain ⟨xs, l'⟩ := pair
    obtain ⟨r', done, eq⟩ := items_mono (FullArguments.bound sc.p) (n - FullArguments.bound sc.p) sc u v
      (l := l) (r := l) rfl hb
    rw [Nat.add_sub_of_le big] at done
    have same : l' = r' := eq
    rw [done, same]
  | error e =>
    cases hn : (bindingShapes n sc u v).run l with
    | error e' =>
      rw [items_quiet n sc u v l e' hn, items_quiet _ sc u v l e hb]
    | ok pair =>
      obtain ⟨xs, l'⟩ := pair
      obtain ⟨r, get, _⟩ := BindingProjection.sound n sc u v (l := l) (r := []) valid hn
      have hit := (BindingProjection.read_ok.mp get).1
      obtain ⟨r', done, _⟩ := BindingProjection.complete (FullArguments.bound sc.p) sc u v
        (l := []) (r := l) valid (BindingProjection.read_ok.mpr ⟨hit, rfl⟩)
      rw [hb] at done
      cases done

/-- Two runs that agree from every memo `V` admits, the first leaving an
admitted memo. -/
def Agree (V : Memo → Prop) (a b : ItemElab α) : Prop :=
  ∀ l, V l → a.run l = b.run l ∧ ∀ x l', a.run l = .ok (x, l') → V l'

variable {V : Memo → Prop}

theorem Agree.ret (x : α) : Agree V (pure x) (pure x) := by
  intro l v
  refine ⟨rfl, fun y l' h => ?_⟩
  change (Except.ok (x, l) : Except (Option Modules.Rejection) _) = .ok (y, l') at h
  cases h
  exact v

theorem Agree.fails (e : Option Modules.Rejection) : Agree V (throw e : ItemElab α) (throw e) :=
  fun _ _ => ⟨rfl, fun _ _ h => by cases h⟩

theorem Agree.bind {a b : ItemElab α} {f g : α → ItemElab β}
    (first : Agree V a b) (next : ∀ x, Agree V (f x) (g x)) : Agree V (a >>= f) (b >>= g) := by
  intro l v
  obtain ⟨same, keep⟩ := first l v
  rw [StateT.run_bind, StateT.run_bind, ← same]
  cases ha : a.run l with
  | error e => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok pair =>
    obtain ⟨x, l'⟩ := pair
    obtain ⟨same', keep'⟩ := next x l' (keep x l' ha)
    exact ⟨same', keep'⟩

/-- Readers that agree give elaborations that agree. -/
theorem items_agree {a b : Reader} (child : ∀ r d, Agree V (a r d) (b r d))
    (sc : NameScope) (pt : Point) (s : Modules.Site) (inside : Bool) (fuel n : Nat) (w : Modules.TyW) :
    Agree V (shapeItems a sc pt s inside fuel n w) (shapeItems b sc pt s inside fuel n w) := by
  induction fuel generalizing inside n w with
  | zero =>
    cases n
    · exact Agree.ret _
    · exact Agree.fails _
  | succ fuel ih =>
    cases n with
    | zero => exact Agree.ret _
    | succ n =>
      cases w with
      | nil => exact Agree.fails _
      | cons tok rest =>
        rw [shapeItems.eq_def a, shapeItems.eq_def b]
        cases tok with
        | const c =>
          dsimp only
          cases elabConst sc pt s c with
          | error e =>
            apply Agree.bind (Agree.fails e)
            intro y
            apply Agree.bind (ih _ _ _)
            rintro ⟨more, r⟩
            exact Agree.ret _
          | ok x =>
            apply Agree.bind (Agree.ret x)
            intro y
            apply Agree.bind (ih _ _ _)
            rintro ⟨more, r⟩
            exact Agree.ret _
        | prim kw =>
          dsimp only
          cases primTy kw
          · exact Agree.fails _
          · apply Agree.bind (ih _ _ _)
            rintro ⟨more, r⟩
            exact Agree.ret _
        | run =>
          dsimp only
          apply Agree.bind (ih _ _ _)
          rintro ⟨es, r⟩
          apply Agree.bind (ih _ _ _)
          rintro ⟨more, t⟩
          dsimp only
          split
          · exact Agree.ret _
          · exact Agree.fails _
        | fnArg q k =>
          dsimp only
          split
          · split
            · exact ih _ _ _
            · exact Agree.fails _
          · exact Agree.fails _
        | name q k =>
          dsimp only
          split
          · split
            · exact Agree.fails _
            · apply Agree.bind (child _ _)
              intro xs
              apply Agree.bind (ih _ _ _)
              rintro ⟨more, r⟩
              exact Agree.ret _
          · split
            · split
              · exact Agree.fails _
              · apply Agree.bind (ih _ _ _)
                rintro ⟨more, r⟩
                exact Agree.ret _
            · exact Agree.fails _
          · split
            · exact Agree.fails _
            · apply Agree.bind (ih _ _ _)
              rintro ⟨as, r⟩
              apply Agree.bind (ih _ _ _)
              rintro ⟨more, t⟩
              exact Agree.ret _

theorem items_settled {sc : NameScope} {n : Nat} (big : FullArguments.bound sc.p ≤ n)
    (u : DeclRef) (v : DeclView) :
    Agree (Valid sc) (bindingShapes n sc u v) (bindingShapes (FullArguments.bound sc.p) sc u v) := by
  intro l valid
  refine ⟨items_settle big u v valid, fun xs l' ok => ?_⟩
  obtain ⟨_, _, next⟩ := BindingProjection.sound n sc u v (l := l) (r := []) valid ok
  exact next

/-- An elaboration whose application reads run deeper than the program's
bound reads what `shapeArgs` reads. -/
theorem args_settled (sc : NameScope) {n : Nat} (big : FullArguments.bound sc.p ≤ n)
    (pt : Point) (site : Modules.Site) (inside : Bool) (k : Nat) (ts : Modules.TyW) :
    (shapeItems (bindingShapes n sc) sc pt site inside (ts.length + 1) k ts).run [] =
      (shapeItems (bindingShapes (FullArguments.bound sc.p) sc) sc pt site inside (ts.length + 1) k ts).run [] :=
  (items_agree (fun u v => items_settled big u v) sc pt site inside _ k ts [] (BindingProjection.empty sc)).1

end Items

/-! ## A const position followed through bindings

`bindingConstFrom` reads each binding scope at most once. The scopes after
the first are `scopeOf` results, so they are among the program's keys, and
past the key count a chain has stopped before its fuel runs out. -/

section Positions

private theorem item_scope {sc : NameScope} {pt : Point} {tok t k : Nat} {next : NameScope}
    {it : Modules.TyW} (hx : ConstStep.binding t next k ∈ Kernel.constItemSteps sc pt tok it) :
    ∃ r b, scopeOf sc r b = some next := by
  unfold Kernel.constItemSteps at hx
  split at hx
  · simp at hx
  · split at hx
    · split at hx
      · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_replicate] at hx
        rcases hx with ⟨i, _, e⟩ | ⟨_, e⟩
        · cases e
          exact ⟨_, _, by assumption⟩
        · cases e
      · simp at hx
    · split at hx
      · split at hx
        · simp only [List.mem_append, List.mem_map, List.mem_replicate] at hx
          rcases hx with ⟨⟨i, a⟩, _, e⟩ | ⟨_, e⟩
          · revert e
            dsimp only
            split <;> intro e <;> cases e
          · cases e
        · simp at hx
      · simp at hx
    · simp at hx
  · simp at hx

private theorem fold_scope {sc : NameScope} {pt : Point} {t k : Nat} {next : NameScope} :
    ∀ (items : List Modules.TyW) (n : Nat) (out : List (List ConstStep)),
      ConstStep.binding t next k ∈ (items.foldl (fun (acc : Nat × List (List ConstStep)) it =>
        (acc.1 + it.length, Kernel.constItemSteps sc pt acc.1 it :: acc.2)) (n, out)).2.reverse.flatten →
      ConstStep.binding t next k ∈ out.reverse.flatten ∨ ∃ r b, scopeOf sc r b = some next := by
  intro items
  induction items with
  | nil => intro n out h; exact .inl h
  | cons it rest ih =>
    intro n out h
    rw [List.foldl_cons] at h
    rcases ih _ _ h with old | found
    · simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.mem_append] at old
      rcases old with o | o
      · exact .inl o
      · exact .inr (item_scope o)
    · exact .inr found

/-- A step that follows a binding names a scope `scopeOf` gives. -/
theorem steps_scope {sc : NameScope} {pt : Point} {start t k : Nat} {items : List Modules.TyW}
    {next : NameScope} (h : ConstStep.binding t next k ∈ Kernel.constSteps sc pt start items) :
    ∃ r b, scopeOf sc r b = some next := by
  unfold Kernel.constSteps at h
  rcases fold_scope items start [] h with nil | found
  · simp at nil
  · exact found

/-- From a chain whose read keys are distinct keys of the program, a read
`e` units deeper reads the same once the fuel and the keys read reach the
key count. -/
theorem position_settles {p : Modules.Program} : ∀ (n e : Nat) (seen : List FullArguments.Key) (src : NameScope)
    (j : Nat), src.p = p → seen.Nodup → (∀ x ∈ seen, x ∈ FullArguments.keys p) → FullArguments.key src ∈ FullArguments.keys p →
    (FullArguments.keys p).length ≤ n + seen.length →
    bindingConstFrom (n + e) seen src j = bindingConstFrom n seen src j := by
  intro n
  induction n with
  | zero =>
    intro e seen src j _ nd sub mem len
    have old : FullArguments.key src ∈ seen := by
      refine Classical.byContradiction fun fresh => ?_
      have nd' : (FullArguments.key src :: seen).Nodup := List.nodup_cons.mpr ⟨fresh, nd⟩
      have sub' : (FullArguments.key src :: seen) ⊆ FullArguments.keys p := by
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · exact h ▸ mem
        · exact sub x h
      have := nd'.length_le_of_subset sub'
      simp only [List.length_cons] at this
      omega
    cases e with
    | zero => rfl
    | succ e => simp only [bindingConstFrom, old, ↓reduceIte]
  | succ n ih =>
    intro e seen src j same nd sub mem len
    rw [show n + 1 + e = (n + e) + 1 by omega]
    by_cases old : FullArguments.key src ∈ seen
    · simp only [bindingConstFrom, old, ↓reduceIte]
    · simp only [bindingConstFrom, old, ↓reduceIte]
      cases hb : src.d.bindsTo with
      | none => rfl
      | some y =>
        obtain ⟨target, args⟩ := y
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases hs : (Kernel.constSteps src none 1 args)[j]? with
        | none => rfl
        | some s =>
          cases s with
          | direct tok c => rfl
          | other => rfl
          | binding t next k =>
            obtain ⟨r, b, scope⟩ := steps_scope (List.mem_of_getElem? hs)
            obtain ⟨_, back, inKeys⟩ := FullArguments.source_key scope
            have np : next.p = p := (congrArg NameScope.p back).symm.trans same
            refine ih e _ next k np (List.nodup_cons.mpr ⟨old, nd⟩) ?_ (same ▸ inKeys)
              (by simp only [List.length_cons]; omega)
            intro x hx
            rcases List.mem_cons.mp hx with h | h
            · exact h ▸ mem
            · exact sub x h

/-- A const position read at any fuel from the program's key count reads
what it reads at that count, from a scope among the program's keys. -/
theorem position_settled {src : NameScope} (mem : FullArguments.key src ∈ FullArguments.keys src.p) {n : Nat}
    (big : FullArguments.bound src.p ≤ n) (j : Nat) :
    bindingConst n src j = bindingConst (FullArguments.bound src.p) src j := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le big
  exact position_settles _ e [] src j rfl List.nodup_nil (fun _ h => by cases h) mem
    (by rw [FullArguments.key_count]; simp)

end Positions

end Kernel.L3.ExpansionFuel
