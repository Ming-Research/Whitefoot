module

public import Whitefoot.Realizes

/-!
# The accesses the source alone gives

A static access list holds one read of each key's bytes and one of a length
that a range reference captured (`oneRead`); the list a step realizes holds as
many reads of a key as it is long and none of such a length, which is in the
reference it reads (`keyWidths`). Every access of the second is, up to which
byte of a key it reads, one of the first, so a judgment of each access's kind, locations and written place
carries from the static list to the realized one.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type}

/-- Each access of `xs` has one of `ys` with its kind, locations and written
place. -/
def Listed (xs ys : List (SAccess Ty)) : Prop :=
  ∀ a ∈ xs, ∃ b ∈ ys, b.kind = a.kind ∧ b.locs = a.locs ∧ b.place = a.place

theorem Listed.refl (xs : List (SAccess Ty)) : Listed xs xs :=
  fun a h => ⟨a, h, rfl, rfl, rfl⟩

theorem Listed.append {xs ys us vs : List (SAccess Ty)} (h : Listed xs us) (g : Listed ys vs) :
    Listed (xs ++ ys) (us ++ vs) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, hb, same⟩ := h a ha
    exact ⟨b, List.mem_append_left _ hb, same⟩
  · obtain ⟨b, hb, same⟩ := g a ha
    exact ⟨b, List.mem_append_right _ hb, same⟩

theorem Listed.flatMap {α : Type} {f g : α → List (SAccess Ty)} {xs : List α}
    (h : ∀ x, Listed (f x) (g x)) : Listed (xs.flatMap f) (xs.flatMap g) := by
  intro a ha
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨b, hb, same⟩ := h x a ha
  exact ⟨b, List.mem_flatMap.mpr ⟨x, hx, hb⟩, same⟩

theorem keyAccesses_listed {kw : ReadWidths} (b : Body Ty) (st : AState Ty) (i : Sym) :
    Listed (keyAccesses kw b st i) (keyAccesses oneRead b st i) := by
  unfold keyAccesses
  cases b.keyVar? i with
  | none => exact .refl _
  | some k =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨0, by simp [oneRead], rfl⟩), rfl, rfl, rfl⟩

theorem resolveWithKeys_listed {f g : Sym → List (SAccess Ty)} (keys : ∀ i, Listed (f i) (g i))
    (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Listed (resolveWithKeys f c st p) (resolveWithKeys g c st p) := by
  unfold resolveWithKeys
  generalize writtenSteps c p = w
  obtain ⟨d, written⟩ := w
  dsimp only
  refine .append (.refl _) (.flatMap fun n => ?_)
  cases written[n]? with
  | none => exact .refl _
  | some s =>
    cases s with
    | key i => exact keys i
    | _ => exact .refl _

/-- Every byte in a dynamic expansion has the locations of the
single static read, including bytes of earlier nested operands. -/
theorem originAccesses_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) :
    ∀ i, Listed (originAccesses kw c st i) (originAccesses oneRead c st i) := by
  suffices ∀ defs (f g : Sym → List (SAccess Ty)), (∀ i, Listed (f i) (g i)) →
      ∀ i, Listed (foldKeyOrigins (directAccesses kw c st) defs f i)
        (foldKeyOrigins (directAccesses oneRead c st) defs g i) from
    this _ _ _ (keyAccesses_listed c.body st)
  intro defs
  induction defs with
  | nil => exact fun _ _ h => h
  | cons pair rest ih =>
    obtain ⟨j, p⟩ := pair
    intro f g h
    rw [foldKeyOrigins, foldKeyOrigins]
    apply ih
    intro i
    by_cases eq : i = j
    · simp only [eq, ↓reduceIte, directAccesses]
      refine Listed.append (resolveWithKeys_listed h c st p) ?_
      intro a ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨_, List.mem_map.mpr ⟨0, by simp [oneRead], rfl⟩, rfl, rfl, rfl⟩
    · simpa only [eq, ↓reduceIte] using h i

theorem valueRead_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Listed (valueRead kw c st p) (valueRead oneRead c st p) := by
  intro a ha
  rw [valueRead_static, valueRead_mem ha]
  exact ⟨_, List.mem_singleton_self _, rfl, rfl, rfl⟩

section
variable {T : Type}
private theorem inputs_listed {k l f g : Sym → List (SAccess T)}
    (keys : ∀ i, Listed (k i) (l i)) (offsets : ∀ i, Listed (f i) (g i))
    (c : Ctx T) (a : AState T) (p : RPlace T) :
    Listed (resolveWithKeys k c a p f) (resolveWithKeys l c a p g) := by
  unfold resolveWithKeys
  generalize writtenSteps c p = w
  obtain ⟨d, ss⟩ := w
  dsimp only
  refine .append (.refl _) (.flatMap fun n => ?_)
  cases ss[n]? with
  | none => exact .refl _
  | some step =>
    cases step <;> repeat' first
      | exact keys _
      | exact offsets _
      | exact Listed.refl _
      | apply Listed.append

theorem resolveInputs_listed (kw : ReadWidths) (c : Ctx T) (a : AState T) (q : RPlace T) :
    Listed (resolveInputs kw c a q) (resolveInputs oneRead c a q) := by
  refine resolveInputs_related Listed kw oneRead c a q Listed.append (fun _ => .refl _)
    (keyAccesses_listed c.body a) (valueRead_listed c a) ?_
    (fun _ _ _ _ k f => inputs_listed k f c a)
  intro i p s hs
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
  exact ⟨_, List.mem_map.mpr ⟨0, by simp [oneRead], rfl⟩, rfl, rfl, rfl⟩

end

theorem resolveAccesses_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Listed (resolveAccesses kw c st p) (resolveAccesses oneRead c st p) := by
  exact resolveWithKeys_listed (keyAccesses_listed c.body st) c st p

theorem leafAccesses_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (l : Leaf Ty) :
    Listed (leafAccesses kw c st l) (leafAccesses oneRead c st l) := by
  cases l with
  | lit => exact .refl _
  | use p m =>
    cases m with
    | bare => exact .append (resolveAccesses_listed c st p) (valueRead_listed c st p)
    | move => exact .append (resolveAccesses_listed c st p) (.refl _)

variable [DecidableEq Ty]

theorem evAccesses_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty) :
    Listed (evAccesses kw c st k e) (evAccesses oneRead c st k e) := by
  cases e <;> simp only [evAccesses]
  all_goals
    repeat' first
      | exact leafAccesses_listed _ _ _
      | exact resolveAccesses_listed _ _ _
      | exact valueRead_listed _ _ _
      | apply Listed.append
      | (apply Listed.flatMap; intro x; try dsimp only)
      | exact Listed.refl _
      | split

theorem nodeAccessesFrom_listed {kw : ReadWidths} (c : Ctx Ty) (k : Nat) (st : AState Ty) (es : List (Ev Ty)) :
    Listed (nodeAccessesFrom kw c k st es) (nodeAccessesFrom oneRead c k st es) := by
  induction es generalizing k st with
  | nil => exact .refl _
  | cons e es ih => exact .append (evAccesses_listed c st k e) (ih _ _)

/-- Every access of a node with its keys' lengths is one of its static list,
but for the byte of a key it reads. -/
theorem nodeAccesses_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) :
    Listed (nodeAccesses kw c st evs) (nodeAccesses oneRead c st evs) :=
  nodeAccessesFrom_listed c 0 st evs


/-- The lookup used at a byte read agrees with every definition in a
checked table. Neither a saved variable nor another definition can
shadow that operand. -/
theorem directKeysOrdered_lookup {tc : TypeCells Ty} {b : Body Ty}
    {prior : List Sym} {defs : List (Sym × RPlace Ty)}
    (ordered : directKeysOrdered tc b prior defs = true) :
    (defs.map Prod.fst).Nodup ∧
    ∀ i p, (i, p) ∈ defs →
      i ∉ prior ∧ b.keyVar? i = none ∧ defs.lookup i = some p := by
  induction defs generalizing prior with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨j, q⟩ := pair
    simp only [directKeysOrdered, Bool.and_eq_true] at ordered
    obtain ⟨unique, lookup⟩ := ih ordered.2
    refine ⟨List.nodup_cons.mpr ⟨?_, unique⟩, ?_⟩
    · intro mem
      obtain ⟨⟨i, p⟩, here, eq⟩ := List.mem_map.mp mem
      change i = j at eq
      subst i
      exact (lookup j p here).1 List.mem_cons_self
    intro i p here
    rcases List.mem_cons.mp here with eq | later
    · cases eq
      exact ⟨by simpa using ordered.1.1.1.1,
        Option.isNone_iff_eq_none.mp ordered.1.1.1.2, by simp⟩
    · obtain ⟨fresh, saved, found⟩ := lookup i p later
      have ne : i ≠ j := fun eq => fresh (List.mem_cons.mpr (.inl eq))
      exact ⟨fun h => fresh (List.mem_cons_of_mem _ h), saved, by
        simp [List.lookup, beq_eq_false_iff_ne.mpr ne, found]⟩

theorem callsTyped_keyOperand {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat}
    {b : Body Ty} (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    {i : Sym} {p : RPlace Ty} (here : (i, p) ∈ b.directKeys) :
    b.keyOperand? i = some p := by
  obtain ⟨_, saved, found⟩ :=
    (directKeysOrdered_lookup (callsTyped_origins ht hb)).2 i p here
  simp only [Body.keyOperand?, saved, found]

end Kernel
