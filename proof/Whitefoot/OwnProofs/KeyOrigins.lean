module

public import Whitefoot.OwnProofs.StaticAccesses

/-! # The ordering of captured operands

A dependency of a direct key has the same meaning at its definition
as at its later use. This holds for ownership checks and access lists.
-/

@[expose] public section

namespace Kernel

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {b : Body Ty}

omit [DecidableEq Ty] in
theorem foldKeyOrigins_absent {α : Type} (make : (Sym → α) → Sym → RPlace Ty → α)
    (env : Sym → α) (defs : List (Sym × RPlace Ty)) (j : Sym)
    (absent : j ∉ defs.map Prod.fst) :
    foldKeyOrigins make defs env j = env j := by
  induction defs generalizing env with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨k, q⟩ := pair
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [foldKeyOrigins, ih _ absent.2]
    exact ite_eq_right absent.1

/-- The source-order interpretation of an operand never has to guess
what a later definition will contribute. -/
theorem directKeysOrdered_agree {α : Type} (make : (Sym → α) → Sym → RPlace Ty → α)
    (env : Sym → α) (before after : List (Sym × RPlace Ty)) (i : Sym) (p : RPlace Ty)
    (ordered : directKeysOrdered tc b [] (before ++ (i, p) :: after) = true)
    {j : Sym} (dep : .key j ∈ p.steps) :
    foldKeyOrigins make before env j =
      foldKeyOrigins make (before ++ (i, p) :: after) env j := by
  by_cases early : j ∈ before.map Prod.fst
  · obtain ⟨⟨k, q⟩, mem, eq⟩ := List.mem_map.mp early
    change k = j at eq
    subst k
    obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
    rw [List.append_assoc, List.cons_append] at ordered ⊢
    have first : directKeysOrdered tc b [] (left ++ (j, q) :: right) = true := by
      suffices ∀ (xs ys : List (Sym × RPlace Ty)) (prior : List Sym),
          directKeysOrdered tc b prior (xs ++ ys) = true →
          directKeysOrdered tc b prior xs = true from
        this _ ((i, p) :: after) [] (by simpa only [List.append_assoc, List.cons_append] using ordered)
      intro xs
      induction xs with
      | nil => intros; rfl
      | cons pair rest ih =>
        obtain ⟨k, r⟩ := pair
        intro ys prior ok
        simp only [List.cons_append, directKeysOrdered, Bool.and_eq_true] at ok ⊢
        exact ⟨ok.1, ih ys _ ok.2⟩
    rw [directKeysOrdered_at make env _ _ _ _ first, directKeysOrdered_at make env _ _ _ _ ordered]
  · rw [foldKeyOrigins_absent make env before j early]
    refine (foldKeyOrigins_absent make env _ j ?_).symm
    intro later
    obtain ⟨⟨k, q⟩, mem, eq⟩ := List.mem_map.mp later
    change k = j at eq
    subst k
    have none_ := ((directKeysOrdered_lookup ordered).2 j q mem).2.1
    have empty : b.syms.filter (·.1 == j) = [] := by
      unfold Body.keyVar? at none_
      simp only [Option.map_eq_none_iff, List.find?_eq_none] at none_
      exact List.filter_eq_nil_iff.mpr none_
    exact early ((directKeysOrdered_dependencies before after i p ordered dep empty).resolve_left
      List.not_mem_nil)

omit [DecidableEq Ty] in
theorem resolveWithKeys_agree {f g : Sym → List (SAccess Ty)} (c : Ctx Ty)
    (st : AState Ty) (p : RPlace Ty) (same : ∀ j, .key j ∈ p.steps → f j = g j) :
    resolveWithKeys f c st p = resolveWithKeys g c st p := by
  have sub : (writtenSteps c p).2 ⊆ p.steps := by
    unfold writtenSteps
    split
    · rename_i _ _ _ _ eq
      rw [eq]
      exact fun _ h => List.mem_cons_of_mem _ h
    · exact List.Subset.refl _
  unfold resolveWithKeys
  generalize writtenSteps c p = w at sub ⊢
  obtain ⟨d, ss⟩ := w
  dsimp only at sub ⊢
  congr 1
  congr 1
  funext n
  cases h : ss[n]? with
  | none => rfl
  | some step =>
    cases step with
    | key i => exact same i (sub (List.mem_of_getElem? h))
    | _ => rfl

/-- Nested operands can use the same table as the enclosing use.
The bytes follow all base, index and extent reads of the operand. -/
theorem originAccesses_direct (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty)
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    {i : Sym} {p : RPlace Ty} (mem : (i, p) ∈ c.body.directKeys) :
    originAccesses kw c st i =
      resolveWithKeys (originAccesses kw c st) c st p ++
        (List.range (kw.key i)).map fun n =>
          ⟨.read, resolve st p, false, none, some (.key ⟨none, i, some n⟩)⟩ := by
  obtain ⟨before, after, defs⟩ := List.append_of_mem mem
  unfold originAccesses
  rw [defs] at ordered ⊢
  rw [directKeysOrdered_at _ _ _ _ _ _ ordered, directAccesses]
  exact congrArg (· ++ _) (resolveWithKeys_agree c st p
    (fun _ dep => directKeysOrdered_agree _ _ before after i p ordered dep))

theorem originsFormed_saved {i : Sym} {x : Sym × String}
    (formed : originsFormed tc b = true)
    (found : b.syms.find? (·.1 == i) = some x) :
    i ∉ b.directKeys.map Prod.fst ∧ i ∉ b.inlineOffsets.map Prod.fst := by
  have saved : b.keyVar? i = some x.2 := by simp [Body.keyVar?, found]
  obtain ⟨ordered, offsets⟩ := Bool.and_eq_true_iff.mp formed
  constructor
  · intro mem
    obtain ⟨⟨j,q⟩,here,eq⟩ := List.mem_map.mp mem
    change j = i at eq
    subst j
    rw [((directKeysOrdered_lookup (Bool.and_eq_true_iff.mp ordered).1).2 i q here).2.1] at saved
    cases saved
  · intro mem
    obtain ⟨y,here,eq⟩ := List.mem_map.mp mem
    have empty := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp offsets y here)).1).1
    simp [eq, saved] at empty

theorem originAccesses_saved (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty)
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    {i : Sym} {x : String} (saved : c.body.keyVar? i = some x) :
    originAccesses kw c st i = keyAccesses kw c.body st i := by
  apply foldKeyOrigins_absent
  intro mem
  obtain ⟨⟨j, q⟩, here, eq⟩ := List.mem_map.mp mem
  change j = i at eq
  subst j
  rw [((directKeysOrdered_lookup ordered).2 i q here).2.1] at saved
  cases saved

/-- The judgment of a place's keys checks the entire operand of each direct
one, including every key inside it. Reapplying this result gives the same
check at any depth in the dependency order. -/
theorem key_direct_operand {c : Ctx Ty} {st : AState Ty}
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    {p q : RPlace Ty} {i : Sym} (valid : keyRejection c st p = none)
    (step : .key i ∈ (writtenSteps c p).2) (mem : (i, q) ∈ c.body.directKeys) :
    accessRejection c st q = none := by
  obtain ⟨_, saved, found⟩ := (directKeysOrdered_lookup ordered).2 i q mem
  apply Option.or_eq_none_iff.mpr
  refine ⟨key_operand_valid valid step (by simp only [Body.keyOperand?, saved, found]), ?_⟩
  have inner := (checkKeySteps_at valid step).2
  obtain ⟨before, after, defs⟩ := List.append_of_mem mem
  unfold keyRejection
  rw [defs] at ordered inner ⊢
  rw [directKeysOrdered_at _ _ _ _ _ _ ordered] at inner
  unfold checkKeySteps at inner ⊢
  apply List.findSome?_eq_none_iff.mpr
  intro s hs
  have clear := List.findSome?_eq_none_iff.mp inner s hs
  cases s with
  | key j =>
    have sub : .key j ∈ q.steps := by
      unfold writtenSteps at hs
      split at hs
      · rename_i _ _ _ _ eq
        rw [eq]
        exact List.mem_cons_of_mem _ hs
      · exact hs
    have eq := directKeysOrdered_agree
      (fun earlier _ r => checkKeySteps c st earlier r) (fun _ => none) before after i q ordered sub
    unfold checkKeySteps at eq
    simp only [eq] at clear
    exact clear
  | _ => rfl

/-- So does a valid access of the place. -/
theorem access_direct_operand {c : Ctx Ty} {st : AState Ty}
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    {p q : RPlace Ty} {i : Sym} (clean : accessRejection c st p = none)
    (step : .key i ∈ (writtenSteps c p).2) (mem : (i, q) ∈ c.body.directKeys) :
    accessRejection c st q = none :=
  key_direct_operand ordered (Option.or_eq_none_iff.mp clean).2 step mem

end Kernel

namespace Kernel
variable {T : Type}

/-- Each nested read belongs to the outer resolution, one recorded
operand's resolution, or a byte of that operand. -/
theorem origin_resolution_induction {c : Ctx T} {st : AState T} {p : RPlace T}
    {kw : ReadWidths} {a : SAccess T}
    (P : RPlace T → Prop) (start : P p)
    (step : ∀ r i q, P r → .key i ∈ (writtenSteps c r).2 → (i, q) ∈ c.body.directKeys → P q)
    (mem : a ∈ resolveWithKeys (originAccesses kw c st) c st p) :
    a ∈ resolveWithKeys (keyAccesses kw c.body st) c st p ∨
    ∃ i q, (i, q) ∈ c.body.directKeys ∧ P q ∧
      (a ∈ resolveWithKeys (keyAccesses kw c.body st) c st q ∨
       ∃ n < kw.key i, a = ⟨.read, resolve st q, false, none, some (.key ⟨none, i, some n⟩)⟩) := by
  let saved := keyAccesses kw c.body st
  let extra := ∃ i q, (i, q) ∈ c.body.directKeys ∧ P q ∧
      (a ∈ resolveWithKeys saved c st q ∨
       ∃ n < kw.key i, a = ⟨.read, resolve st q, false, none, some (.key ⟨none, i, some n⟩)⟩)
  let used := fun i => ∃ r, P r ∧ .key i ∈ (writtenSteps c r).2
  have lift {env : Sym → List (SAccess T)} (h : ∀ i, used i → a ∈ env i → a ∈ saved i ∨ extra)
      (q : RPlace T) (ok : P q) (hit : a ∈ resolveWithKeys env c st q) :
      a ∈ resolveWithKeys saved c st q ∨ extra := by
    by_cases e : extra
    · exact .inr e
    left
    unfold resolveWithKeys at hit ⊢
    generalize ws : writtenSteps c q = w at hit ⊢
    obtain ⟨d, ss⟩ := w
    dsimp only at hit ⊢
    rcases List.mem_append.mp hit with hit | hit
    · exact List.mem_append_left _ hit
    obtain ⟨n, hn, hit⟩ := List.mem_flatMap.mp hit
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, hn, ?_⟩)
    cases eq : ss[n]? with
    | none => simp [eq] at hit
    | some s =>
      cases s with
      | key i => exact (h i ⟨q, ok, by rw [ws]; exact List.mem_of_getElem? eq⟩ (by simpa only [eq] using hit)).resolve_right e
      | _ => simpa only [eq] using hit
  refine lift ?_ p start mem
  suffices ∀ defs : List (Sym × RPlace T), defs ⊆ c.body.directKeys →
      ∀ env : Sym → List (SAccess T), (∀ i, used i → a ∈ env i → a ∈ saved i ∨ extra) →
      ∀ i, used i → a ∈ foldKeyOrigins (directAccesses kw c st) defs env i → a ∈ saved i ∨ extra from
    this _ (fun _ h => h) saved (fun _ _ h => .inl h)
  intro defs
  induction defs with
  | nil => exact fun _ _ h => h
  | cons pair rest ih =>
    obtain ⟨j, q⟩ := pair
    intro sub env h
    rw [foldKeyOrigins]
    apply ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    intro i has hit
    split at hit
    · rename_i same
      subst i
      obtain ⟨r, valid, atKey⟩ := has
      have ok := step r j q valid atKey (sub List.mem_cons_self)
      right
      rcases List.mem_append.mp hit with hit | hit
      · rcases lift h q ok hit with plain | nested
        · exact ⟨j, q, sub List.mem_cons_self, ok, .inl plain⟩
        · exact nested
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hit
        exact ⟨j, q, sub List.mem_cons_self, ok, .inr ⟨n, List.mem_range.mp hn, rfl⟩⟩
    · exact h i has hit

theorem origin_resolution_cases {c : Ctx T} {st : AState T} {p : RPlace T}
    {kw : ReadWidths} {a : SAccess T}
    (mem : a ∈ resolveWithKeys (originAccesses kw c st) c st p) :
    a ∈ resolveWithKeys (keyAccesses kw c.body st) c st p ∨
    ∃ i q, (i, q) ∈ c.body.directKeys ∧
      (a ∈ resolveWithKeys (keyAccesses kw c.body st) c st q ∨
       ∃ n < kw.key i, a = ⟨.read, resolve st q, false, none, some (.key ⟨none, i, some n⟩)⟩) := by
  simpa only [true_and] using
    origin_resolution_induction (fun _ => True) trivial (fun _ _ _ _ _ _ => trivial) mem

theorem origin_resolution_valid [DecidableEq T] {c : Ctx T} {st : AState T} {p : RPlace T}
    {kw : ReadWidths} {a : SAccess T}
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    (clean : accessRejection c st p = none)
    (mem : a ∈ resolveWithKeys (originAccesses kw c st) c st p) :
    a ∈ resolveWithKeys (keyAccesses kw c.body st) c st p ∨
    ∃ i q, (i, q) ∈ c.body.directKeys ∧ accessRejection c st q = none ∧
      (a ∈ resolveWithKeys (keyAccesses kw c.body st) c st q ∨
       ∃ n < kw.key i, a = ⟨.read, resolve st q, false, none, some (.key ⟨none, i, some n⟩)⟩) :=
  origin_resolution_induction (fun q => accessRejection c st q = none) clean
    (fun _ _ _ valid key here => access_direct_operand ordered valid key here) mem

end Kernel

namespace Kernel

/-- A property common to every basic resolution, every computed
value and every byte also holds of their ordered expansion. -/
theorem resolveInputs_all {T : Type} {kw : ReadWidths} {c : Ctx T} {a : AState T}
    {p : RPlace T} (P : SAccess T → Prop)
    (plain : ∀ q, ∀ s ∈ resolveWithKeys (keyAccesses kw c.body a) c a q, P s)
    (value : ∀ q, ∀ s ∈ valueRead kw c a q, P s)
    (byte : ∀ q i n, P ⟨.read, resolve a q, false, none, some (.key ⟨none,i,some n⟩)⟩) :
    ∀ s ∈ resolveInputs kw c a p, P s := by
  intro s mem
  have origin : ∀ q, s ∈ resolveWithKeys (originAccesses kw c a) c a q → P s := by
    intro q h
    rcases origin_resolution_cases h with h | ⟨i, r, _, h | ⟨n, _, rfl⟩⟩
    · exact plain _ _ h
    · exact plain _ _ h
    · exact byte r i n
  rcases resolveInputs_cases mem with h | ⟨r,_,h | h⟩
  · exact origin _ h
  · exact origin _ h
  · exact value _ _ h

end Kernel
