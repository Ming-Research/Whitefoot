import Whitefoot.TypeProof.FixedPoint
import Whitefoot.TypeProof.Interfaces
import Whitefoot.TypeProof.Cycles

/-! # Property tables and layout reports on a module's input (#1558)

A module's input and the whole program build different inventories. On
a set of identities closed under the types their fields name, the two
give the same rows. Every read of a type's row, parts, fields and
places then agrees at a type naming only such identities.

The summary and placement tables are iterated to different bounds,
each stopping at its own fixed point. Both bounds are reached through
`FieldParams`. The pure rounds agree at every depth on the closed set,
so both results agree there. -/

namespace Kernel.L3.ModuleTables

open FixedPoint (FieldParams)

/-! ## Reads at a type's head -/

/-- Both inventories give one declaration to the identity a type names. -/
def Head (a b : Inventory) (t : Ty) : Prop :=
  ∀ d ts cs fas fs, t = .named d ts cs fas fs → a.find? d = b.find? d

section Head
variable {a b : Inventory} {t : Ty} (h : Head a b t)
include h

theorem rowOf_eq : rowOf a t = rowOf b t := by
  cases t with
  | named d ts cs fas fs => simp only [rowOf, h d ts cs fas fs rfl]
  | int bits s =>
    by_cases h8 : bits = 8
    · subst h8; first | rfl | simp [rowOf]
    by_cases h16 : bits = 16
    · subst h16; first | rfl | simp [rowOf]
    by_cases h32 : bits = 32
    · subst h32; first | rfl | simp [rowOf]
    first | simp [rowOf, h8, h16, h32] | (unfold rowOf; split <;> simp_all)
  | float bits =>
    by_cases h32 : bits = 32
    · subst h32; first | rfl | simp [rowOf]
    first | simp [rowOf, h32] | (unfold rowOf; split <;> simp_all)
  | unit => rfl
  | param => rfl
  | run paged => cases paged <;> first | rfl | simp [rowOf]

theorem declOf_eq : a.declOf t = b.declOf t := by
  cases t with
  | named d ts cs fas fs => exact h d ts cs fas fs rfl
  | int => rfl
  | float => rfl
  | unit => rfl
  | param => rfl
  | run => rfl

theorem modifierOf_eq : a.modifierOf t = b.modifierOf t := by
  unfold Inventory.modifierOf
  rw [declOf_eq h]

theorem declFieldTys_eq (ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) :
    declFieldTys a t ts cs fas fs = declFieldTys b t ts cs := by
  unfold declFieldTys
  rw [declOf_eq h]

theorem partsStepTys_eq (ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) (c : PartsCell) :
    partsStepTys a t ts cs fas fs c = partsStepTys b t ts cs fas fs c := by
  cases c <;> first | rfl | exact declFieldTys_eq h ts cs fas fs

theorem ownedStepTys_eq : ownedStepTys a t = ownedStepTys b t := by
  cases t with
  | named d ts cs fas fs =>
    show partsStepTys a (.named d ts cs fas fs) ts cs fas fs (rowOf a (.named d ts cs fas fs)).parts =
      partsStepTys b (.named d ts cs fas fs) ts cs fas fs (rowOf b (.named d ts cs fas fs)).parts
    rw [rowOf_eq h, partsStepTys_eq h]
  | int => rfl
  | float => rfl
  | unit => rfl
  | param => rfl
  | run => rfl

theorem stateStepTys_eq : stateStepTys a t = stateStepTys b t := by
  unfold stateStepTys
  rw [rowOf_eq h]

theorem dropStepTys_eq : dropStepTys a t = dropStepTys b t := by
  unfold dropStepTys
  rw [ownedStepTys_eq h, stateStepTys_eq h]

theorem elementType_eq : elementType a t = elementType b t := by
  unfold elementType
  rw [rowOf_eq h]

theorem copyLocal_eq (ctx : List Bound) : copyLocal a ctx t = copyLocal b ctx t := by
  unfold copyLocal
  rw [rowOf_eq h]
  generalize (rowOf b t).copy = c
  cases c <;> cases t <;>
    first | rfl | exact congrArg (· == Modifier.none) (modifierOf_eq h)

theorem dropLocal_eq (ctx : List Bound) : dropLocal a ctx t = dropLocal b ctx t := by
  unfold dropLocal
  rw [rowOf_eq h]
  generalize (rowOf b t).drop = c
  cases c <;> cases t <;>
    first | rfl | exact congrArg (· != Modifier.nodrop) (modifierOf_eq h)

theorem eqLocal_eq (ctx : List Bound) : eqLocal a ctx t = eqLocal b ctx t := by
  unfold eqLocal
  rw [rowOf_eq h]
  generalize (rowOf b t).eq = c
  cases c <;> cases t <;>
    first | rfl | exact congrArg (· == Modifier.none) (modifierOf_eq h)

theorem excludesConst_eq : excludesConst a t = excludesConst b t := by
  unfold excludesConst
  rw [rowOf_eq h]

theorem placeStepTys_eq : placeStepTys a t = placeStepTys b t := by
  cases t with
  | named d ts cs fas fs => simp only [placeStepTys, rowOf_eq h, declFieldTys_eq h]
  | int => rfl
  | float => rfl
  | unit => rfl
  | param => rfl
  | run => rfl

theorem ownPlaceSum_eq (s : ValuePlace) : ownPlaceSum a t s = ownPlaceSum b t s := by
  unfold ownPlaceSum
  rw [rowOf_eq h]

theorem layoutStepTys_eq : layoutStepTys a t = layoutStepTys b t := by
  unfold layoutStepTys
  rw [rowOf_eq h]
  generalize (rowOf b t).layout = c
  cases c <;> cases t <;> first | rfl | exact ownedStepTys_eq h

theorem layoutFieldSteps_eq : layoutFieldSteps a t = layoutFieldSteps b t := by
  unfold layoutFieldSteps
  rw [rowOf_eq h]
  generalize (rowOf b t).layout = c
  cases c <;> cases t <;>
    first | rfl | simp only [declOf_eq h, layoutStepTys_eq h]

/-- The four follows of the summary tables read a type through its head. -/
theorem hitAt_eq (P : Follow) (hP : P ∈ [copyFollow, dropFollow, eqFollow, constFollow]) :
    P.hitAt a t = P.hitAt b t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact congrArg (!·) (copyLocal_eq h [])
  · exact congrArg (!·) (dropLocal_eq h [])
  · exact congrArg (!·) (eqLocal_eq h [])
  · exact excludesConst_eq h

theorem steps_eq (P : Follow) (hP : P ∈ [copyFollow, dropFollow, eqFollow, constFollow]) :
    P.steps a t = P.steps b t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact ownedStepTys_eq h
  · exact dropStepTys_eq h
  · exact ownedStepTys_eq h
  · exact ownedStepTys_eq h

end Head

/-! ## Types that name only relevant identities -/

/-- Every nominal a type names, at any depth, is relevant. -/
def Known (rel : DeclId → Prop) (t : Ty) : Prop := ∀ id ∈ t.namedIn.map Prod.fst, rel id

section Known
variable {rel : DeclId → Prop}

private theorem namedInList_eq (ts : List Ty) : Ty.namedInList ts = ts.flatMap Ty.namedIn := by
  induction ts <;> simp [Ty.namedInList, *]

theorem known_named {d : DeclId} {ts : List Ty} {cs : List CArg} {fas : List FnTy} {fs : List FnTy} :
    Known rel (.named d ts cs fas fs) ↔ rel d ∧ ∀ t ∈ ts, Known rel t := by
  constructor
  · intro h
    refine ⟨h d (by simp [Ty.namedIn]), fun t ht id hid => h id ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hid
    rw [Ty.namedIn, namedInList_eq, List.map_cons]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, List.mem_flatMap.mpr ⟨t, ht, hx⟩, rfl⟩)
  · rintro ⟨hd, rest⟩ id hid
    rw [Ty.namedIn, namedInList_eq, List.map_cons] at hid
    rcases List.mem_cons.mp hid with rfl | hid
    · exact hd
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hid
      obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
      exact rest t ht _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem known_run {p : Bool} {e : Ty} : Known rel (.run p e) ↔ Known rel e := Iff.rfl

theorem known_leaf {t : Ty} (h : t.namedIn = []) : Known rel t := by
  intro id hid
  rw [h] at hid
  cases hid

theorem known_param (j : Nat) : Known rel (.param j) := known_leaf rfl

theorem known_option (opt : rel (.prelude "Option")) {v : Ty} (hv : Known rel v) :
    Known rel (Ty.option v) := by
  show Known rel (.named (.prelude "Option") [v] [] [])
  refine known_named.mpr ⟨opt, fun t ht => ?_⟩
  rw [List.mem_singleton.mp ht]
  exact hv

theorem known_subst {σ : List Ty} {ρ : List CArg} {φ : List FnTy} {φ : List FnTy} (args : ∀ u ∈ σ, Known rel u) :
    ∀ t : Ty, Known rel t → Known rel (t.subst σ ρ φ φ) := by
  intro t
  induction t using tyInduction with
  | int b s => intro h; exact h
  | float b => intro h; exact h
  | unit => intro h; exact h
  | param j =>
    intro _
    show Known rel (σ.getD j (.param j))
    rw [List.getD_eq_getElem?_getD]
    cases e : σ[j]? with
    | none => exact known_param j
    | some u => exact args u (List.mem_of_getElem? e)
  | named d ts cs fas fs ih =>
    intro h
    obtain ⟨hd, hs⟩ := known_named.mp h
    rw [Ty.subst, substList_eq_map]
    refine known_named.mpr ⟨hd, fun u hu => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact ih t ht (hs t ht)
  | run p e ih =>
    intro h
    exact known_run.mpr (ih (known_run.mp h))

theorem known_withArgs : ∀ t : Ty, Known rel t → ∀ x ∈ t.withArgs, Known rel x := by
  intro t
  induction t using tyInduction with
  | int b s =>
    intro h x hx
    change x ∈ [Ty.int b s] at hx
    rw [List.mem_singleton.mp hx]
    exact h
  | float b =>
    intro h x hx
    change x ∈ [Ty.float b] at hx
    rw [List.mem_singleton.mp hx]
    exact h
  | unit =>
    intro h x hx
    change x ∈ [Ty.unit] at hx
    rw [List.mem_singleton.mp hx]
    exact h
  | param j =>
    intro h x hx
    change x ∈ [Ty.param j] at hx
    rw [List.mem_singleton.mp hx]
    exact h
  | named d ts cs fas fs ih =>
    intro h x hx
    change x ∈ Ty.named d ts cs fas fs :: Ty.withArgsList ts at hx
    rw [withArgsList_eq] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
      exact ih t ht ((known_named.mp h).2 t ht) x hx
  | run p e ih =>
    intro h x hx
    change x ∈ Ty.run p e :: Ty.withArgs e at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact ih (known_run.mp h) x hx

theorem known_target {f : Field} (h : Known rel f.ty) {j : DeclId}
    (hj : j ∈ LayoutSearch.targets f) : rel j := by
  unfold LayoutSearch.targets at hj
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hj
  cases x with
  | named i ts cs fas fs =>
    cases e
    exact (known_named.mp (known_withArgs f.ty h _ hx)).1
  | int => cases e
  | float => cases e
  | unit => cases e
  | param => cases e
  | run => cases e

theorem known_element {inv : Inventory} {t e : Ty} (ht : Known rel t)
    (he : elementType inv t = some e) : Known rel e := by
  unfold elementType at he
  generalize (rowOf inv t).parts = c at he
  cases t with
  | named d ts cs fas fs =>
    cases ts with
    | nil => cases c <;> cases he
    | cons x xs =>
      cases c <;> try cases he
      exact (known_named.mp ht).2 _ List.mem_cons_self
  | run p u =>
    cases c <;> try cases he
    exact known_run.mp ht
  | int => cases c <;> cases he
  | float => cases c <;> cases he
  | unit => cases c <;> cases he
  | param => cases c <;> cases he

/-- The key of a declaration at a capacity form names only that declaration. -/
theorem keyKnown (inv : Inventory) {i : DeclId} (hi : rel i) (c : Cap) :
    Known rel (keyTy inv (i, c)) := by
  refine known_named.mpr ⟨hi, fun t ht => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  exact known_param j

end Known

/-! ## Two inventories with the same rows on a closed set -/

private theorem find?_filter {l : List (DeclId × Decl)} (i : DeclId) :
    l.find? (·.1 == i) = (l.filter (·.1 == i)).head? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x.1 = i
    · simp [List.find?_cons, List.filter_cons, e]
    · simpa [List.find?_cons, List.filter_cons, e] using ih

theorem mem_keys {inv : Inventory} {i : DeclId} {c : Cap} :
    (i, c) ∈ keys inv ↔ ∃ d, (i, d) ∈ inv.decls.filter (·.1 == i) ∧ c ∈ capsOf d.cparams := by
  unfold keys
  constructor
  · intro h
    obtain ⟨⟨j, d⟩, mem, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c', hc, e⟩ := List.mem_map.mp h
    cases e
    exact ⟨d, List.mem_filter.mpr ⟨mem, by simp⟩, hc⟩
  · rintro ⟨d, mem, hc⟩
    exact List.mem_flatMap.mpr ⟨(i, d), (List.mem_filter.mp mem).1, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

/-- `rel` holds the prelude's `Option`, which an entry step names, and is
closed under the types the fields of its first rows name. -/
structure Agree (a b : Inventory) (rel : DeclId → Prop) : Prop where
  rows : ∀ i, rel i → a.decls.filter (·.1 == i) = b.decls.filter (·.1 == i)
  option : rel (.prelude "Option")
  fields : ∀ i, rel i → ∀ d, a.find? i = some d → ∀ f ∈ d.allFields, Known rel f.ty

section Agree
variable {a b : Inventory} {rel : DeclId → Prop} (h : Agree a b rel)
include h

theorem Agree.find {i : DeclId} (hi : rel i) : a.find? i = b.find? i := by
  unfold Inventory.find?
  rw [find?_filter, find?_filter, h.rows i hi]

theorem Agree.keys_iff {i : DeclId} (hi : rel i) (c : Cap) : (i, c) ∈ keys a ↔ (i, c) ∈ keys b := by
  rw [mem_keys, mem_keys, h.rows i hi]

theorem Agree.head {t : Ty} (ht : Known rel t) : Head a b t := by
  rintro d ts cs fas fs rfl
  exact h.find (known_named.mp ht).1

theorem Agree.arc {i j : DeclId} (hi : rel i) (arc : LayoutSearch.Arc a i j) : rel j := by
  unfold LayoutSearch.Arc LayoutSearch.dependencies at arc
  cases found : a.find? i with
  | none => rw [found] at arc; cases arc
  | some d =>
    rw [found] at arc
    obtain ⟨f, hf, hj⟩ := List.mem_flatMap.mp arc
    exact known_target (h.fields i hi d found f hf) hj

theorem Agree.partsKnown {d : DeclId} {ts : List Ty} {cs : List CArg} {fas : List FnTy} {fs : List FnTy}
    (ht : Known rel (.named d ts cs fas fs)) (c : PartsCell) :
    ∀ u ∈ partsStepTys a (.named d ts cs fas fs) ts cs fas fs c, Known rel u := by
  obtain ⟨hd, args⟩ := known_named.mp ht
  have fields : ∀ u ∈ declFieldTys a (.named d ts cs fas fs) ts cs fas fs, Known rel u := by
    intro u hu
    unfold declFieldTys at hu
    cases found : a.declOf (.named d ts cs fas fs) with
    | none => rw [found] at hu; cases hu
    | some decl =>
      rw [found] at hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      exact known_subst args _ (h.fields d hd decl found f hf)
  have take : ∀ u ∈ ts.take 1, Known rel u := fun u hu => args u (List.mem_of_mem_take hu)
  have entries : ∀ u ∈ (ts.take 1).map Ty.option, Known rel u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact known_option h.option (take v hv)
  cases c <;> first | exact fields | exact take | exact entries | (intro u hu; cases hu)

theorem Agree.ownedKnown {t : Ty} (ht : Known rel t) : ∀ u ∈ ownedStepTys a t, Known rel u := by
  cases t with
  | named d ts cs fas fs => exact h.partsKnown ht _
  | int => intro u hu; cases hu
  | float => intro u hu; cases hu
  | unit => intro u hu; cases hu
  | param => intro u hu; cases hu
  | run => intro u hu; cases hu

theorem Agree.stateKnown {t : Ty} (ht : Known rel t) : ∀ u ∈ stateStepTys a t, Known rel u := by
  intro u hu
  unfold stateStepTys at hu
  generalize (rowOf a t).drop = c at hu
  cases t with
  | named d ts cs fas fs =>
    cases c <;> first | exact (known_named.mp ht).2 u (List.mem_of_mem_take hu) | cases hu
  | int => cases c <;> cases hu
  | float => cases c <;> cases hu
  | unit => cases c <;> cases hu
  | param => cases c <;> cases hu
  | run => cases c <;> cases hu

theorem Agree.stepsKnown (P : Follow) (hP : P ∈ [copyFollow, dropFollow, eqFollow, constFollow])
    {t : Ty} (ht : Known rel t) : ∀ u ∈ P.steps a t, Known rel u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact h.ownedKnown ht
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact h.ownedKnown ht u hu
    · exact h.stateKnown ht u hu
  · exact h.ownedKnown ht
  · exact h.ownedKnown ht

theorem Agree.placeKnown {t : Ty} (ht : Known rel t) : ∀ p ∈ placeStepTys a t, Known rel p.1 := by
  cases t with
  | named d ts cs fas fs =>
    obtain ⟨_, args⟩ := known_named.mp ht
    have fields := h.partsKnown ht .fieldsOwned
    have take : ∀ u ∈ ts.take 1, Known rel u := fun u hu => args u (List.mem_of_mem_take hu)
    intro p hp
    simp only [placeStepTys] at hp
    generalize (rowOf a (.named d ts cs fas fs)).parts = c at hp
    cases c <;> first
      | (obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp; exact fields v hv)
      | (obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp; exact take v hv)
      | (obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp; exact known_option h.option (take v hv))
      | cases hp
  | int => intro p hp; cases hp
  | float => intro p hp; cases hp
  | unit => intro p hp; cases hp
  | param => intro p hp; cases hp
  | run => intro p hp; cases hp

theorem Agree.layoutKnown {t : Ty} (ht : Known rel t) : ∀ u ∈ layoutStepTys a t, Known rel u := by
  intro u hu
  unfold layoutStepTys at hu
  generalize (rowOf a t).layout = c at hu
  cases c <;> cases t <;> first
    | exact h.ownedKnown ht u hu
    | exact (known_named.mp ht).2 u (List.mem_of_mem_take hu)
    | cases hu

theorem Agree.reachKnown {t u : Ty} (ht : Known rel t) (path : Reach (layoutStepTys a) t u) :
    Known rel u := by
  induction path with
  | refl => exact ht
  | step t v w hv _ ih => exact ih (h.layoutKnown ht v hv)

end Agree

/-! ## Rounds of a table over a key list -/

private theorem get_rows {α : Type} (zero : α) (ks : List (DeclId × Cap)) (f : DeclId × Cap → α)
    (k : DeclId × Cap) :
    (((ks.map fun k => (k, f k)).find? (·.1 == k)).map (·.2)).getD zero =
      if k ∈ ks then f k else zero := by
  induction ks with
  | nil => simp
  | cons i ks ih =>
    by_cases e : i = k
    · subst e
      simp
    · simpa [List.find?_cons, e, Ne.symm e] using ih

/-- Rounds with no test for a fixed point. -/
def iter {α : Type} (step : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => step (iter step n s)

private theorem iter_comm {α : Type} (step : α → α) (s : α) :
    ∀ n, iter step n (step s) = step (iter step n s)
  | 0 => rfl
  | n + 1 => congrArg step (iter_comm step s n)

private theorem iterateRounds_iter {α : Type} [BEq α] (step : α → α) :
    ∀ n s, ∃ j, j ≤ n ∧ iterateRounds step n s = iter step j s := by
  intro n
  induction n with
  | zero => intro s; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    intro s
    rw [iterateRounds]
    by_cases hs : (step s == s) = true
    · rw [ite_eq_left hs]
      exact ⟨0, Nat.zero_le _, rfl⟩
    · rw [ite_eq_right hs]
      obtain ⟨j, hj, e⟩ := ih (step s)
      exact ⟨j + 1, Nat.succ_le_succ hj, e.trans (iter_comm step s j)⟩

/-- A stable iteration ends where every longer run of pure rounds ends. -/
theorem stable_iter {α : Type} [BEq α] {step : α → α} {seed : α} {bound N : Nat}
    (st : Stable step seed bound) (hN : bound ≤ N) :
    iterateRounds step bound seed = iter step N seed := by
  obtain ⟨fixed, _⟩ := st
  obtain ⟨j, hj, e⟩ := iterateRounds_iter step bound seed
  have later : ∀ k, iter step (j + k) seed = iterateRounds step bound seed := by
    intro k
    induction k with
    | zero => exact e.symm
    | succ k ih =>
      show step (iter step (j + k) seed) = _
      rw [ih]
      exact fixed
  have := later (N - j)
  rw [Nat.add_sub_of_le (Nat.le_trans hj hN)] at this
  exact this.symm

private theorem foldl_congr {α β : Type} {f g : α → β → α} {l : List β} (x : α)
    (h : ∀ acc, ∀ u ∈ l, f acc u = g acc u) : l.foldl f x = l.foldl g x := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih =>
    simp only [List.foldl_cons]
    rw [h x u List.mem_cons_self]
    exact ih _ (fun acc v hv => h acc v (List.mem_cons_of_mem _ hv))

/-! ## The four summary tables -/

private theorem sumMap (P : Follow) (inv : Inventory) (S : Table) (ts : List Ty) :
    sumList P inv S ts = ts.map (sumTy P inv S) := by
  induction ts <;> simp [sumList, *]

/-- One key's value in a summary round. -/
def value (P : Follow) (inv : Inventory) (S : Table) (k : DeclId × Cap) : Summary :=
  (P.steps inv (keyTy inv k)).foldl (fun (acc : Summary) u => acc.join (sumTy P inv S u))
    ({ hit := P.hitAt inv (keyTy inv k) } : Summary)

theorem get_round (P : Follow) (inv : Inventory) (S : Table) (k : DeclId × Cap) :
    Table.get (round P inv S) k = if k ∈ keys inv then value P inv S k else {} :=
  get_rows ({} : Summary) (keys inv) (value P inv S) k

theorem get_init (inv : Inventory) (k : DeclId × Cap) : Table.get (initTable inv) k = {} :=
  (get_rows ({} : Summary) (keys inv) (fun _ => {}) k).trans (by split <;> rfl)

private theorem five {P : Follow} (hP : P ∈ [copyFollow, dropFollow, eqFollow, constFollow]) :
    P ∈ [copyFollow, dropFollow, eqFollow, constFollow, layoutFollow] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP ⊢
  rcases hP with e | e | e | e <;> simp [e]

section Tables
variable {a b : Inventory} {rel : DeclId → Prop}

theorem sumTy_eq (P : Follow) (hit : ∀ t, Head a b t → P.hitAt a t = P.hitAt b t)
    {S T : Table} (same : ∀ i c, rel i → S.get (i, c) = T.get (i, c)) :
    ∀ t : Ty, Known rel t → sumTy P a S t = sumTy P b T t := by
  intro t
  induction t using tyInduction with
  | int bits s =>
    intro _
    rw [sumTy, sumTy, hit (.int bits s) (fun _ _ _ x => by cases x)]
  | float bits =>
    intro _
    rw [sumTy, sumTy, hit (.float bits) (fun _ _ _ x => by cases x)]
  | unit =>
    intro _
    rw [sumTy, sumTy, hit .unit (fun _ _ _ x => by cases x)]
  | param j => intro _; rw [sumTy, sumTy]
  | run p e _ =>
    intro _
    rw [sumTy, sumTy, hit (.run p e) (fun _ _ _ x => by cases x)]
  | named d ts cs fas fs ih =>
    intro ht
    obtain ⟨hd, args⟩ := known_named.mp ht
    have hargs : ts.map (sumTy P a S) = ts.map (sumTy P b T) :=
      List.map_congr_left fun x hx => ih x hx (args x hx)
    rw [sumTy, sumTy, sumMap, sumMap, hargs, same d _ hd]

variable (h : Agree a b rel)
include h

theorem value_eq (P : Follow) (hP : P ∈ [copyFollow, dropFollow, eqFollow, constFollow])
    {S T : Table} (same : ∀ j c, rel j → S.get (j, c) = T.get (j, c)) {i : DeclId} (hi : rel i)
    (c : Cap) : value P a S (i, c) = value P b T (i, c) := by
  have key : keyTy a (i, c) = keyTy b (i, c) := by
    simp only [keyTy, h.find hi]
  have known : Known rel (keyTy b (i, c)) := keyKnown b hi c
  have head := h.head known
  unfold value
  rw [key, steps_eq head P hP, hitAt_eq head P hP]
  apply foldl_congr
  intro acc u hu
  have hu' : u ∈ P.steps a (keyTy b (i, c)) := by
    rw [steps_eq head P hP]
    exact hu
  show acc.join (sumTy P a S u) = acc.join (sumTy P b T u)
  rw [sumTy_eq P (fun t ht => hitAt_eq ht P hP) same u (h.stepsKnown P hP known u hu')]

theorem rounds_agree (P : Follow) (hP : P ∈ [copyFollow, dropFollow, eqFollow, constFollow]) :
    ∀ n i c, rel i →
      Table.get (iter (round P a) n (initTable a)) (i, c) =
        Table.get (iter (round P b) n (initTable b)) (i, c) := by
  intro n
  induction n with
  | zero => intro i c _; exact (get_init a _).trans (get_init b _).symm
  | succ n ih =>
    intro i c hi
    show Table.get (round P a (iter (round P a) n (initTable a))) (i, c) =
      Table.get (round P b (iter (round P b) n (initTable b))) (i, c)
    rw [get_round, get_round]
    by_cases ka : (i, c) ∈ keys a
    · rw [ite_eq_left ka, ite_eq_left ((h.keys_iff hi c).mp ka)]
      exact value_eq h P hP ih hi c
    · rw [ite_eq_right ka, ite_eq_right fun kb => ka ((h.keys_iff hi c).mpr kb)]

theorem summaries_agree (pa : FieldParams a) (pb : FieldParams b) (P : Follow)
    (hP : P ∈ [copyFollow, dropFollow, eqFollow, constFollow]) {i : DeclId} (hi : rel i) (c : Cap) :
    Table.get (summaries P a) (i, c) = Table.get (summaries P b) (i, c) := by
  have sa := FixedPoint.stable (round P a) (initTable a) (roundBound a)
    (FixedPoint.ordinary pa P (five hP))
  have sb := FixedPoint.stable (round P b) (initTable b) (roundBound b)
    (FixedPoint.ordinary pb P (five hP))
  unfold summaries
  rw [stable_iter sa (Nat.le_max_left (roundBound a) (roundBound b)),
    stable_iter sb (Nat.le_max_right (roundBound a) (roundBound b))]
  exact rounds_agree h P hP _ i c hi

end Tables

/-! ## The placement table -/

private theorem placesMap (inv : Inventory) (S : PlaceTable) (ts : List Ty) :
    placeSumsList inv S ts = ts.map (placeSums inv S) := by
  induction ts <;> simp [placeSumsList, *]

/-- The fold of one key's placement round over its steps. -/
def placeFound (L : List (Ty × ValuePlace)) (F : Ty → List PlaceSum) : PlaceSum :=
  L.foldl (fun (acc : PlaceSum) (p : Ty × ValuePlace) => acc.join ((F p.1).getD p.2.idx {})) {}

/-- One key's value in a placement round. -/
def placeValue (inv : Inventory) (S : PlaceTable) (k : DeclId × Cap) : PlaceSum :=
  let found := placeFound (placeStepTys inv (keyTy inv k)) (placeSums inv S)
  { found with refused := (S.get k).refused <|> found.refused }

theorem get_placeRound (inv : Inventory) (S : PlaceTable) (k : DeclId × Cap) :
    PlaceTable.get (placeRound inv S) k = if k ∈ keys inv then placeValue inv S k else {} :=
  get_rows ({} : PlaceSum) (keys inv) (placeValue inv S) k

theorem get_placeInit (inv : Inventory) (k : DeclId × Cap) :
    PlaceTable.get ((keys inv).map fun k => (k, ({} : PlaceSum))) k = {} :=
  (get_rows ({} : PlaceSum) (keys inv) (fun _ => {}) k).trans (by split <;> rfl)

theorem placeFound_congr {L : List (Ty × ValuePlace)} {F G : Ty → List PlaceSum}
    (hfg : ∀ p ∈ L, F p.1 = G p.1) : placeFound L F = placeFound L G := by
  unfold placeFound
  exact foldl_congr _ fun acc p hp => by simp only [hfg p hp]

section Places
variable {a b : Inventory} {rel : DeclId → Prop} (h : Agree a b rel)
include h

theorem placeSums_eq {S T : PlaceTable} (same : ∀ i c, rel i → S.get (i, c) = T.get (i, c)) :
    ∀ t : Ty, Known rel t → placeSums a S t = placeSums b T t := by
  intro t
  induction t using tyInduction with
  | int bits s =>
    intro _
    have own : ownPlaceSum a (.int bits s) = ownPlaceSum b (.int bits s) :=
      funext (ownPlaceSum_eq (t := .int bits s) (fun _ _ _ x => by cases x))
    rw [placeSums, placeSums, own]
  | float bits =>
    intro _
    have own : ownPlaceSum a (.float bits) = ownPlaceSum b (.float bits) :=
      funext (ownPlaceSum_eq (t := .float bits) (fun _ _ _ x => by cases x))
    rw [placeSums, placeSums, own]
  | unit =>
    intro _
    have own : ownPlaceSum a .unit = ownPlaceSum b .unit :=
      funext (ownPlaceSum_eq (t := .unit) (fun _ _ _ x => by cases x))
    rw [placeSums, placeSums, own]
  | param j => intro _; rw [placeSums, placeSums]
  | run p e _ =>
    intro _
    have own : ownPlaceSum a (.run p e) = ownPlaceSum b (.run p e) :=
      funext (ownPlaceSum_eq (t := .run p e) (fun _ _ _ x => by cases x))
    rw [placeSums, placeSums, own]
  | named d ts cs fas fs ih =>
    intro ht
    obtain ⟨hd, args⟩ := known_named.mp ht
    have hargs : ts.map (placeSums a S) = ts.map (placeSums b T) :=
      List.map_congr_left fun x hx => ih x hx (args x hx)
    have own : ownPlaceSum a (.named d ts cs fas fs) = ownPlaceSum b (.named d ts cs fas fs) :=
      funext (ownPlaceSum_eq (h.head ht))
    rw [placeSums, placeSums, placesMap, placesMap, hargs, same d _ hd, own]

theorem placeValue_eq {S T : PlaceTable} (same : ∀ j c, rel j → S.get (j, c) = T.get (j, c))
    {i : DeclId} (hi : rel i) (c : Cap) : placeValue a S (i, c) = placeValue b T (i, c) := by
  have key : keyTy a (i, c) = keyTy b (i, c) := by
    simp only [keyTy, h.find hi]
  have known : Known rel (keyTy b (i, c)) := keyKnown b hi c
  have head := h.head known
  have found : placeFound (placeStepTys a (keyTy a (i, c))) (placeSums a S) =
      placeFound (placeStepTys b (keyTy b (i, c))) (placeSums b T) := by
    rw [key, placeStepTys_eq head]
    apply placeFound_congr
    intro p hp
    have hp' : p ∈ placeStepTys a (keyTy b (i, c)) := by
      rw [placeStepTys_eq head]
      exact hp
    exact placeSums_eq h same p.1 (h.placeKnown known p hp')
  unfold placeValue
  rw [found, same i c hi]

theorem placeRounds_agree : ∀ n i c, rel i →
    PlaceTable.get (iter (placeRound a) n ((keys a).map fun k => (k, ({} : PlaceSum)))) (i, c) =
      PlaceTable.get (iter (placeRound b) n ((keys b).map fun k => (k, ({} : PlaceSum)))) (i, c) := by
  intro n
  induction n with
  | zero => intro i c _; exact (get_placeInit a _).trans (get_placeInit b _).symm
  | succ n ih =>
    intro i c hi
    show PlaceTable.get (placeRound a (iter (placeRound a) n _)) (i, c) =
      PlaceTable.get (placeRound b (iter (placeRound b) n _)) (i, c)
    rw [get_placeRound, get_placeRound]
    by_cases ka : (i, c) ∈ keys a
    · rw [ite_eq_left ka, ite_eq_left ((h.keys_iff hi c).mp ka)]
      exact placeValue_eq h ih hi c
    · rw [ite_eq_right ka, ite_eq_right fun kb => ka ((h.keys_iff hi c).mpr kb)]

theorem places_agree (pa : FieldParams a) (pb : FieldParams b) {i : DeclId} (hi : rel i) (c : Cap) :
    PlaceTable.get (placeSummaries a) (i, c) = PlaceTable.get (placeSummaries b) (i, c) := by
  have sa := FixedPoint.stable (placeRound a) _ _ (FixedPoint.placement pa)
  have sb := FixedPoint.stable (placeRound b) _ _ (FixedPoint.placement pb)
  unfold placeSummaries
  rw [stable_iter sa (Nat.le_max_left (roundBoundBy a siteCount) (roundBoundBy b siteCount)),
    stable_iter sb (Nat.le_max_right (roundBoundBy a siteCount) (roundBoundBy b siteCount))]
  exact placeRounds_agree h _ i c hi

/-! ## Layout reports -/

/-- TYPE-2's reports agree when both sides start from the same relevant
types and order the eligible sites alike. -/
theorem layout_agree (walks : LayoutSearch.Agreement) (reports : LayoutReports.Agreement)
    {left right : LayoutReports.Source} {xs : List Ty} (starts : ∀ t ∈ xs, Known rel t)
    (sites : LayoutReports.CorrespondOn left right a xs) :
    LayoutReports.faults left a xs = LayoutReports.faults right b xs :=
  layoutFaultsAgree walks reports (relevant := rel) ⟨fun _ hi => h.find hi, fun _ hi _ arc => h.arc hi arc⟩
    rfl (fun t ht _ _ _ path => (known_named.mp (h.reachKnown (starts t ht) path)).1)
    (fun t ht _ path => layoutFieldSteps_eq (h.head (h.reachKnown (starts t ht) path))) sites

end Places

/-! ## The module's input -/

open ModuleInput (read key known InventoryAgreement Tables)

/-- Each type TYPE-2 starts from is one of the module's own declarations at
its own parameters, so it names only that declaration. -/
theorem starts_known {inv : Inventory} {ds : List (Modules.ModId × Modules.FileId × Modules.DeclView)}
    {m : Modules.ModId} {rel : DeclId → Prop} (own : ∀ k, rel (.program m k)) :
    ∀ t ∈ LayoutReports.starts inv ds m, Known rel t := by
  intro t ht
  unfold LayoutReports.starts at ht
  obtain ⟨⟨n, f, d⟩, _, e⟩ := List.mem_filterMap.mp ht
  change (if m == n then (inv.find? (.program n d.name)).map (ownInstance (.program n d.name))
    else none) = some t at e
  by_cases same : (m == n) = true
  · rw [ite_eq_left same] at e
    have hn : m = n := Modules.modId_eq_of_beq same
    subst hn
    cases found : inv.find? (.program m d.name) with
    | none => rw [found] at e; cases e
    | some decl =>
      rw [found] at e
      cases e
      refine known_named.mpr ⟨own d.name, fun u hu => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      exact known_param j
  · rw [ite_eq_right same] at e
    cases e

/-- What the module's input gives the agreement above. Each field is a
fact about the source that neither `Lookups` nor `Expansions` states;
`moduleTableInputs` in `TypeProof/ModuleTableInputs.lean` proves them.

- `agree`: both inventories give `key p m` the same rows, and the fields
  of those rows name only `key` identities. This needs the input's
  nominal declarations at each `key` identity to be the whole program's,
  in order; `boundsOf` to read the same interface through `groupScope`
  and `scopeOf`; every nominal a retained declaration's elaboration names
  to resolve to a record of the input; and no implementation record of a
  referenced module to redeclare an interface struct or enum (TYPE-6).
- `input`, `whole`: every field names only its declaration's type
  parameters. This needs only the source shape of the declarations, so
  both inventories take the one proof.
- `items`: the const items of the requested interfaces and of the
  module's own interface name only `key` identities. An interface's const
  chain can reach the module itself, which only an acyclic graph rules out.
- `starts`: TYPE-2 starts from the same types.
- `sites`: TYPE-2 orders each cycle's eligible sites alike; for a bundle,
  the selected library records keep their place in the library's row
  order. -/
structure Sources (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : Modules.ModId) :
    Prop where
  agree : Agree ((read p m).inventory pr l3) (Inventory.ofProgram pr l3 p) (key p m)
  input : FieldParams ((read p m).inventory pr l3)
  whole : FieldParams (Inventory.ofProgram pr l3 p)
  items : ∀ n, (n = m ∨ n ∈ (read p m).interfaces) → ∀ other,
    ∀ c ∈ (constProgramWith pr l3 p n (interfaceDecls p n) other).items, known p m c.ty
  starts : LayoutReports.starts ((read p m).inventory pr l3) (read p m).nominals m =
    LayoutReports.starts (Inventory.ofProgram pr l3 p) p.nominals m
  sites : LayoutReports.CorrespondOn
    (LayoutReports.source pr l3 (read p m).program (read p m).nominals (read p m).order)
    (LayoutReports.source pr l3 p p.nominals p.unitOrdinal) ((read p m).inventory pr l3)
    (LayoutReports.starts ((read p m).inventory pr l3) (read p m).nominals m)

section Sources
variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : Modules.ModId}

theorem inventoryAgreement_of (s : Sources pr l3 p m) : InventoryAgreement pr l3 p m where
  find _ hid := s.agree.find hid
  rows _ ht := ⟨rowOf_eq (s.agree.head ht), declOf_eq (s.agree.head ht),
    elementType_eq (s.agree.head ht)⟩
  items := s.items
  arguments t ht := known_withArgs (rel := key p m) t ht
  elements _ ht _ he := known_element (rel := key p m) ht he
  fields id ts cs fas fs ht d found f hf := by
    obtain ⟨hid, args⟩ := (known_named (rel := key p m)).mp ht
    exact known_subst args _ (s.agree.fields id hid d ((s.agree.find hid).trans found) f hf)

theorem layout_of (walks : LayoutSearchExact) (reports : LayoutReportsExact) (s : Sources pr l3 p m) :
    ((read p m).checks pr l3).layout = (ModuleInput.original pr l3 p m).layout := by
  have walkLaw : LayoutSearch.Laws := walks
  have reportLaw : LayoutReports.Laws := reports
  have same := layout_agree s.agree walkLaw.agreement reportLaw.agreement
    (starts_known (rel := key p m) (m := m) fun k => (Or.inl rfl : key p m (.program m k))) s.sites
  have faults : layoutCycleFaults pr l3 (read p m).program ((read p m).inventory pr l3)
      (read p m).nominals (read p m).order m =
      layoutCycleFaults pr l3 p (Inventory.ofProgram pr l3 p) p.nominals p.unitOrdinal m := by
    unfold layoutCycleFaults
    rw [same, s.starts]
  exact congrArg (List.map fun r => (Modules.Stage.semantic, r)) faults

theorem tables_of (walks : LayoutSearchExact) (reports : LayoutReportsExact) (s : Sources pr l3 p m) :
    Tables pr l3 p m where
  inventory := inventoryAgreement_of s
  properties _ hid cap :=
    ⟨fun follow hf => summaries_agree s.agree s.input s.whole follow hf hid cap,
      places_agree s.agree s.input s.whole hid cap⟩
  layout := layout_of walks reports s

end Sources

end Kernel.L3.ModuleTables

namespace Kernel

open L3.ModuleInput (Checked Lookups Expansions)

/-- The module's input gives `Sources` from the checks, the lookups of
every unit module and the module's expansions. -/
def ModuleTableInputs : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    (∀ n ∈ p.unitModules, Lookups pr l3 p n) → Expansions pr l3 p m →
    L3.ModuleTables.Sources pr l3 p m

/-- The tables and TYPE-2's reports of a module's input are the whole
program's, given the agreements of the layout search and reports and
what the input gives. -/
theorem moduleTableSources_of (walks : LayoutSearchExact) (reports : LayoutReportsExact)
    (inputs : ModuleTableInputs) : ModuleTableSources := by
  intro pr l3 p u checked m hm looks expand
  exact L3.ModuleTables.tables_of walks reports (inputs pr l3 p u checked m hm looks expand)

end Kernel
