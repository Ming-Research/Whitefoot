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

theorem valueRead_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Listed (valueRead kw c st p) (valueRead oneRead c st p) := by
  intro a ha
  rw [valueRead_static, valueRead_mem ha]
  exact ⟨_, List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- The one static read of a key's bytes has the locations of each of them. -/
theorem operandRead_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (i : Sym) (p : RPlace Ty) :
    Listed (operandRead kw c st i p) (operandRead oneRead c st i p) := by
  unfold operandRead
  split
  · intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨keyByte st i p 0, List.mem_map.mpr ⟨0, by simp [oneRead], rfl⟩, rfl, rfl, rfl⟩
  · exact valueRead_listed c st p

private theorem resolveWith_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty)
    {f g k l : Sym → List (SAccess Ty)} (listed : ∀ i, Listed (f i) (g i)) (keys : ∀ i, Listed (k i) (l i)) :
    Listed (resolveWith f k kw c st p) (resolveWith g l oneRead c st p) := by
  unfold resolveWith
  generalize writtenSteps c p = w
  obtain ⟨d, written⟩ := w
  dsimp only
  refine .append (.refl _) (.flatMap fun n => ?_)
  cases written[n]? with
  | none => exact .refl _
  | some s =>
    cases s with
    | key i => exact .append (keys i) (keyAccesses_listed c.body st i)
    | index _ i | segment _ i => exact .append (listed i) (.refl _)
    | range _ i j => exact .append (.append (listed i) (listed j)) (.refl _)
    | page _ i => exact .append (.append (listed i) (.refl _)) (.refl _)
    | _ => exact .refl _

theorem resolveAccesses_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Listed (resolveAccesses kw c st p) (resolveAccesses oneRead c st p) := by
  have inner : ∀ i, Listed (nestedReads c st i kw) (nestedReads c st i oneRead) := by
    refine fun i => nestedReads_induct (c := c) (st := st) (fun f => Listed (f kw) (f oneRead)) (.refl _) ?_ i
    intro j q child ih
    exact .append (resolveWith_listed c st q (fun j => .append (.refl _) (ih j)) ih) (operandRead_listed c st j q)
  exact resolveWith_listed c st p (fun i => .append (.refl _) (inner i)) inner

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

end Kernel
