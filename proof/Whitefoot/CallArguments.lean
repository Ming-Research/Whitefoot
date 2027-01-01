module

public import Whitefoot.CallPlaces
public import Whitefoot.StateSource

/-!
# The arguments a call is given, by the callee's parameters (CALL-6, EFF-5)

`callInfoBy` evaluates the arguments in order and keeps the value of each under its
parameter's name, the references apart from the values. `ArgumentsRead` says what chapter
9 has at each parameter's ordinal. Where the callee's parameters have the same names and
modes in both, the one follows from the other argument by argument.
-/

@[expose] public section


namespace Kernel.CallPlaces

/-! ## Lists read by name -/

private theorem mapM_index {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
    ∀ i : Nat, xs[i]?.map g = ys[i]?.map some
  | [], ys, h, i => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, ys, h, i => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, tail, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases i with
    | zero => simp [hy]
    | succ i => simpa using mapM_index tail i

private theorem lookup_from {α : Type} {g : α → Option (String × String)} {n v : String} : ∀ {xs : List α},
    (xs.filterMap g).lookup n = some v → ∃ p ∈ xs, g p = some (n, v)
  | [], h => by cases h
  | x :: xs, h => by
    cases e : g x with
    | none =>
      rw [List.filterMap_cons_none e] at h
      obtain ⟨p, mem, eq⟩ := lookup_from h
      exact ⟨p, List.mem_cons_of_mem _ mem, eq⟩
    | some q =>
      obtain ⟨k, w⟩ := q
      rw [List.filterMap_cons_some e] at h
      cases same : n == k with
      | true =>
        simp only [List.lookup, same] at h
        cases h
        obtain rfl := eq_of_beq same
        exact ⟨x, List.mem_cons_self, e⟩
      | false =>
        simp only [List.lookup, same] at h
        obtain ⟨p, mem, eq⟩ := lookup_from h
        exact ⟨p, List.mem_cons_of_mem _ mem, eq⟩

private theorem lookup_to {α : Type} {g : α → Option (String × String)} {key : α → String}
    (keyed : ∀ p q, g p = some q → q.1 = key p) {n v : String} : ∀ {xs : List α}, (xs.map key).Nodup →
    ∀ p ∈ xs, g p = some (n, v) → (xs.filterMap g).lookup n = some v
  | [], _, _, mem, _ => by cases mem
  | x :: xs, nd, p, mem, here => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [List.filterMap_cons_some here]
      simp [List.lookup]
    · have rest := lookup_to keyed nd.2 p tail here
      cases e : g x with
      | none => rw [List.filterMap_cons_none e]; exact rest
      | some q =>
        obtain ⟨k, w⟩ := q
        have other : (n == k) = false := beq_eq_false_iff_ne.mpr fun same => nd.1 (by
          have eq : key x = key p := (keyed x _ e).symm.trans (same.symm.trans (keyed p _ here))
          rw [eq]
          exact List.mem_map.mpr ⟨p, tail, rfl⟩)
        rw [List.filterMap_cons_some e]
        simpa only [List.lookup, other] using rest

private theorem first_named {α : Type} {key : α → String} : ∀ {xs : List α} {i : Nat} {p : α}, (xs.map key).Nodup →
    xs[i]? = some p → xs.findIdx? (key · == key p) = some i
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, p, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.findIdx?_cons]
  | x :: xs, i + 1, p, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.getElem?_cons_succ] at h
    have other : (key x == key p) = false := beq_eq_false_iff_ne.mpr fun same =>
      nd.1 (same ▸ List.mem_map.mpr ⟨p, List.mem_of_getElem? h, rfl⟩)
    rw [List.findIdx?_cons, other, first_named nd.2 h]
    rfl

/-! ## The parameters of both readings -/

variable {σ : StateSetting} {T K : Type} {b : Boundary T K}

/-- The value `v` of the argument at the ordinal `i` is what chapter 9 has there: the
paths of a reference, or the value of a by-value argument. -/
def ArgumentAt (b : Boundary T K) (args : List CallArg) (canon name : String → String)
    (paths : Nat → String → List CodePath) (i : Nat) (v : String) : Prop :=
  ∀ p, b.params[i]? = some p →
    if p.mode = .owned then ∃ move src offsets w, args[i]? = some (.byValue move src offsets w) ∧ canon v = name w
    else args[i]? = some (.ref (paths i (canon v)))

/-- `ArgumentsRead`, from the arguments one by one. A value the call is given is that of a
by-value parameter. -/
theorem argumentsRead {value : String → Tree → Option (List (Act σ) × String)} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ} {args : List CallArg}
    {canon name : String → String} {paths : Nat → String → List CodePath}
    (made : callInfoBy value dc nm result site = some (acts, info))
    (order : dc.args.map (·.1) = b.params.map (·.name)) (distinct : (b.params.map (·.name)).Nodup)
    (arity : args.length = b.params.length)
    (modes : ∀ p ∈ b.params, ∀ ty, dc.decl.ctx.params.lookup p.name = some ty →
      (σ.referent ty).isSome = (p.mode != .owned))
    (operands : ∀ (i : Nat) n a as v, dc.args[i]? = some (n, a) → value (nm s!"argument {n}") a = some (as, v) →
      ArgumentAt b args canon name paths i v) :
    ArgumentsRead info canon b args name paths ∧ ∀ x v, info.values.lookup x = some v → x ∈ b.valueParams := by
  unfold callInfoBy at made
  obtain ⟨parts, read, eq⟩ := Option.map_eq_some_iff.mp made
  cases eq
  have each := mapM_index read
  -- the evaluated argument at each ordinal
  have part : ∀ (i : Nat) p, b.params[i]? = some p → ∃ a ty as v, dc.args[i]? = some (p.name, a) ∧
      dc.decl.ctx.params.lookup p.name = some ty ∧ value (nm s!"argument {p.name}") a = some (as, v) ∧
      parts[i]? = some (p.name, as, v, (σ.referent ty).isSome) := by
    intro i p hp
    have named := congrArg (fun l : List String => l[i]?) order
    simp only [List.getElem?_map, hp, Option.map_some] at named
    obtain ⟨⟨n, a⟩, ha, hn⟩ := Option.map_eq_some_iff.mp named
    obtain rfl : n = p.name := hn
    have here := each i
    rw [ha, Option.map_some] at here
    obtain ⟨q, hq, made⟩ := Option.map_eq_some_iff.mp here.symm
    obtain ⟨ty, hty, made⟩ := Option.bind_eq_some_iff.mp made.symm
    obtain ⟨⟨as, v⟩, hv, made⟩ := Option.bind_eq_some_iff.mp made
    cases made
    exact ⟨a, ty, as, v, ha, hty, hv, hq⟩
  have len : parts.length = b.params.length := by
    have one : dc.args.length = b.params.length := by simpa using congrArg List.length order
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro more
      have here := each b.params.length
      rw [List.getElem?_eq_none (Nat.le_of_eq one), List.getElem?_eq_getElem more] at here
      simp at here
    · apply Nat.le_of_not_lt
      intro more
      have here := each parts.length
      rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem (by rw [one]; exact more)] at here
      simp at here
  have keys : parts.map (·.1) = b.params.map (·.name) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases hp : b.params[i]? with
    | none =>
      rw [List.getElem?_eq_none (by rw [len]; exact List.getElem?_eq_none_iff.mp hp)]
      rfl
    | some p =>
      obtain ⟨_, _, _, _, _, _, _, here⟩ := part i p hp
      rw [here]
      rfl
  have distinct' : (parts.map (·.1)).Nodup := keys ▸ distinct
  refine ⟨⟨distinct, arity, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mem, mode⟩ := List.mem_filter.mp hp
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨a, ty, as, v, ha, hty, hv, here⟩ := part i p at_
    have isRef : (σ.referent ty).isSome = true := (modes p mem ty hty).trans mode
    have arg := operands i _ a as v ha hv p at_
    rw [ite_eq_right (bne_iff_ne.mp mode)] at arg
    refine ⟨i, v, first_named distinct at_, ?_, arg⟩
    refine lookup_to (key := (·.1)) ?_ distinct' _ (List.mem_of_getElem? here) ?_
    · rintro ⟨n, as', v', ref⟩ q h
      cases ref <;> simp at h
      rw [← h]
    · simp only [isRef, ↓reduceIte]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mem, mode⟩ := List.mem_filter.mp hp
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨a, ty, as, v, ha, hty, hv, here⟩ := part i p at_
    have owned : p.mode = .owned := beq_iff_eq.mp mode
    have isRef : (σ.referent ty).isSome = false := (modes p mem ty hty).trans (by rw [owned]; rfl)
    have arg := operands i _ a as v ha hv p at_
    rw [ite_eq_left owned] at arg
    obtain ⟨move, src, offsets, w, arg, same⟩ := arg
    refine ⟨i, move, src, offsets, w, v, first_named distinct at_, arg, ?_, same⟩
    refine lookup_to (key := (·.1)) ?_ distinct' _ (List.mem_of_getElem? here) ?_
    · rintro ⟨n, as', v', ref⟩ q h
      cases ref <;> simp at h
      rw [← h]
    · simp only [isRef, Bool.false_eq_true, ↓reduceIte]
  · intro x v h
    obtain ⟨⟨n, as, w, ref⟩, mem, eq⟩ := lookup_from h
    cases ref <;> simp at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    have short : i < b.params.length := len ▸ (List.getElem?_eq_some_iff.mp at_).1
    have hp := List.getElem?_eq_getElem short
    obtain ⟨_, ty, _, _, _, hty, _, here⟩ := part i _ hp
    rw [at_, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at here
    obtain ⟨called, _, _, isRef⟩ := here
    have inside : b.params[i] ∈ b.params := List.getElem_mem short
    have mode := modes _ inside ty hty
    refine List.mem_map.mpr ⟨b.params[i], List.mem_filter.mpr ⟨inside, ?_⟩, called.symm⟩
    rw [← isRef] at mode
    exact beq_iff_eq.mpr (Decidable.byContradiction fun other => by
      rw [bne_iff_ne.mpr other] at mode
      cases mode)

end Kernel.CallPlaces
