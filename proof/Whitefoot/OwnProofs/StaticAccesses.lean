import Whitefoot.Realizes

/-!
# The accesses the source alone gives

A static access list holds one read of each key's bytes (`oneRead`); the
list a step realizes holds as many as the key is long (`keyWidths`). Every
access of the second is, up to which byte of a key it reads, one of the
first, so a judgment of each access's kind, locations and written place
carries from the static list to the realized one.
-/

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

theorem keyAccesses_listed {kw : KeyWidths} (b : Body Ty) (st : AState Ty) (i : Sym) :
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

theorem resolveAccesses_listed {kw : KeyWidths} (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Listed (resolveAccesses kw c st p) (resolveAccesses oneRead c st p) := by
  unfold resolveAccesses
  generalize writtenSteps c p = w
  obtain ⟨d, written⟩ := w
  dsimp only
  refine .append (.refl _) (.flatMap fun n => ?_)
  cases written[n]? with
  | none => exact .refl _
  | some s =>
    cases s with
    | key i => exact keyAccesses_listed c.body st i
    | _ => exact .refl _

theorem leafAccesses_listed {kw : KeyWidths} (c : Ctx Ty) (st : AState Ty) (l : Leaf Ty) :
    Listed (leafAccesses kw c st l) (leafAccesses oneRead c st l) := by
  cases l with
  | lit => exact .refl _
  | use p m => cases m <;> exact .append (resolveAccesses_listed c st p) (.refl _)

/-- A list of accesses that are all reads. -/
def AllRead (l : List (SAccess Ty)) : Prop := ∀ sa ∈ l, sa.kind = .read

theorem AllRead.nil : AllRead ([] : List (SAccess Ty)) := fun sa h => by simp at h

theorem AllRead.append {l m : List (SAccess Ty)} (a : AllRead l) (b : AllRead m) : AllRead (l ++ m) :=
  fun sa h => (List.mem_append.mp h).elim (a sa) (b sa)

theorem AllRead.single {sa : SAccess Ty} (h : sa.kind = .read) : AllRead [sa] :=
  fun x hx => by rw [List.mem_singleton.mp hx]; exact h

theorem allRead_resolveAccesses {kw : KeyWidths} (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    AllRead (resolveAccesses kw c st p) := fun _ h => resolveAccesses_read h

variable [DecidableEq Ty]

theorem evAccesses_listed {kw : KeyWidths} (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty) :
    Listed (evAccesses kw c st k e) (evAccesses oneRead c st k e) := by
  cases e <;> simp only [evAccesses]
  all_goals
    repeat' first
      | exact leafAccesses_listed _ _ _
      | exact resolveAccesses_listed _ _ _
      | apply Listed.append
      | (apply Listed.flatMap; intro x; try dsimp only)
      | exact Listed.refl _
      | split

theorem nodeAccessesFrom_listed {kw : KeyWidths} (c : Ctx Ty) (k : Nat) (st : AState Ty) (es : List (Ev Ty)) :
    Listed (nodeAccessesFrom kw c k st es) (nodeAccessesFrom oneRead c k st es) := by
  induction es generalizing k st with
  | nil => exact .refl _
  | cons e es ih => exact .append (evAccesses_listed c st k e) (ih _ _)

/-- Every access of a node with its keys' lengths is one of its static list,
but for the byte of a key it reads. -/
theorem nodeAccesses_listed {kw : KeyWidths} (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) :
    Listed (nodeAccesses kw c st evs) (nodeAccesses oneRead c st evs) :=
  nodeAccessesFrom_listed c 0 st evs

end Kernel
