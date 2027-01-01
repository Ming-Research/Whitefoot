module

public import Whitefoot.DescribeProof.ReferencesSelect.Leads
public import Whitefoot.StateProof.Header.Written

/-!
# The steps a location names are steps of types (#2263)

A location names a path of a version by steps that each carry the tag of the
value they pass (`TagSteps`). Those are steps of the version's type (`TypeLeads`)
in a value with those tags (`steps_lead`), or, in the version of a range formal,
an element and steps below it (`steps_projected`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.HeaderPlaces StateProof.Writes DescribeProof.ReferencesSelect

variable {σ : StateSetting}

/-- The tag of the value at each path of a content that may be absent. -/
def tagsOf (o : Option Owned) : Path → Option Nat := fun p => (o.bind fun a => a.at? p).bind Owned.tag?

theorem tagsOf_nil (o : Option Owned) : tagsOf o [] = o.bind Owned.tag? := by
  cases o with
  | none => rfl
  | some a => simp only [tagsOf, Option.bind_some, at_nil]

theorem tagsOf_below (o : Option Owned) (t : Path) :
    (fun r => tagsOf o (t ++ r)) = tagsOf (o.bind fun a => a.at? t) := by
  funext r
  cases o with
  | none => rfl
  | some a => simp only [tagsOf, Option.bind_some, rel_at?_append]

theorem steps_lead {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    projected = false → ∀ {o : Option Owned} {q : Path}, s = tagsTo o q → TypeLeads σ (tagsOf o) ty q t := by
  induction h with
  | here =>
    intro _ o q eq
    cases q with
    | nil => exact .nil _ _
    | cons => cases eq
  | field hf _ ih =>
    intro _ o q eq
    cases q with
    | nil => cases eq
    | cons j q =>
      obtain ⟨head, rest⟩ := List.cons.inj (eq.trans (tagsTo_cons o j q))
      obtain ⟨_, rfl⟩ := Prod.mk.inj head
      have way := ih rfl rest
      rw [← tagsOf_below o [_]] at way
      exact .cons [_] q _ _ (.field _ _ _ hf) way
  | payload hv hf hn _ ih =>
    intro _ o q eq
    cases q with
    | nil => cases eq
    | cons j q =>
      obtain ⟨head, rest⟩ := List.cons.inj (eq.trans (tagsTo_cons o j q))
      obtain ⟨tag, rfl⟩ := Prod.mk.inj head
      have tag := (tagsOf_nil o).trans tag.symm
      have way := ih rfl rest
      rw [← tagsOf_below o [_]] at way
      exact .cons [_] q _ _ (.payload _ _ _ _ _ hv hf (by rw [tag]; rfl) (hn.trans tag.symm)) way
  | @index projected ty el t x b e rest s he hb _ ih =>
    intro flat o q eq
    subst flat
    have numbers := (congrArg (List.map Prod.snd) eq).trans (tagsTo_numbers q o)
    rw [List.map_append, hb, List.map_cons] at numbers
    have path : q = σ.toRelSetting.slotPath ty e.2 ++ s.map Prod.snd := by
      rw [← numbers]
      simp [slotsBelow, RelSetting.slotPath]
    subst path
    rw [tagsTo_append, show b ++ e :: s = (b ++ [e]) ++ s by simp] at eq
    have long : (b ++ [e]).length = (tagsTo o (σ.toRelSetting.slotPath ty e.2)).length := by
      have one := congrArg List.length (tagsTo_numbers (σ.toRelSetting.slotPath ty e.2) o)
      have two := congrArg List.length hb
      rw [List.length_map] at one two
      rw [one]
      simp [slotsBelow, RelSetting.slotPath, two]
    have way := ih rfl (List.append_inj eq long).2
    rw [← tagsOf_below] at way
    rcases StateSetting.wild_cases he with elem | entry
    · exact .cons _ _ _ _ (.slot e.2 _ elem) way
    · exact .cons _ _ _ _ (.entry e.2 _ entry) way

/-- The version of a range formal holds the elements of its run. -/
theorem steps_projected (laws : StateLaws σ) {o : Option Owned} {ty t : σ.Ty} {P : SPath} {q : Path}
    (h : TagSteps σ true ty P (tagsTo o q) t) (run : (σ.element ty).isSome = true) :
    (q = [] ∧ ty = t) ∨ ∃ k r el, q = k :: r ∧ σ.element ty = some el ∧
      TypeLeads σ (tagsOf (o.bind fun a => a.at? [k])) el r t := by
  generalize eq : tagsTo o q = s at h
  cases h with
  | here =>
    cases q with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons => cases eq
  | @field _ _ el _ f g i _ _ hf _ =>
    obtain ⟨_, no⟩ := (StateProof.Writes.step_apart laws (a := .int 0 false 0) (s := .field f) (t := [i]) (el := el)
      (by simp [ObservationStep.part, hf])).2.2 run
    cases no
  | @payload _ _ el _ vn f vs n i _ _ hv hf hn _ =>
    obtain ⟨_, no⟩ := (StateProof.Writes.step_apart laws (a := .agg false n .nil) (s := .payload vn f) (t := [i]) (el := el)
      (by simp [ObservationStep.part, hv, hf, Owned.tag?, hn])).2.2 run
    cases no
  | @index _ _ el _ x b e _ s he hb rest =>
    obtain rfl := List.map_eq_nil_iff.1 (show b.map Prod.snd = [] from hb)
    cases q with
    | nil => cases eq
    | cons k q =>
      obtain ⟨_, tail⟩ := List.cons.inj ((tagsTo_cons o k q).symm.trans eq)
      rcases StateSetting.wild_cases he with elem | entry
      · exact .inr ⟨k, q, el, rfl, elem, steps_lead rest rfl tail.symm⟩
      · rw [(laws.entry_alone _ _ entry).1] at run
        cases run

/-- A covered location contributes its prefix and the suffix from
the same choice, also when the last step is a selected map entry. -/
theorem location_way {l : HeaderLoc} {projected : Bool} {ty at_ : σ.Ty} {s : Tagged} {last : SPath}
    (steps : LocSteps σ l last projected ty s at_) : ∃ P, TagSteps σ projected ty P s at_ := by
  unfold LocSteps at steps
  split at steps
  · obtain ⟨T, s1, s2, t, eq, one, two⟩ := steps
    rw [eq]
    exact ⟨_, one.append two⟩
  · exact ⟨_, steps⟩

/-- A path a location names is reached by one way of tagged steps. -/
theorem named_way (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {w : Owned} {ty at_ : σ.Ty} {q : Path}
    (h : l.names σ projected w ty at_ q = true) : ∃ P, TagSteps σ projected ty P (tagsTo (some w) q) at_ := by
  exact location_way (names_steps laws h)

theorem placed_path {src : RangeSource} {l : HeaderLoc} {base : Option Place} {parent : Option Held} {ty : σ.Ty}
    {w : Owned} {at_ : Option σ.Ty} {p : Place} (h : src.placed σ l base parent (some ty) (some w) at_ p = true) :
    ∃ q tp, src.versionPath base parent p = some q ∧ at_ = some tp ∧
      l.names σ src.projection.isSome w ty tp q = true := by
  unfold RangeSource.placed at h
  cases path : src.versionPath base parent p with
  | none =>
    rw [path] at h
    cases h
  | some q =>
    rw [path] at h
    cases at_ with
    | none => cases h
    | some tp => exact ⟨q, tp, rfl, rfl, h⟩

/-- Each place a written argument holds is one its location names, at the type the
argument gives it. -/
theorem held_named (laws : StateLaws σ) {src : RangeSource} {base : Option Place} {parent : Option Held} {arg : Held} {refTy : Option σ.Ty}
    {rty ty : σ.Ty} {w : Owned} (within : src.within σ base parent (some arg) refTy (some ty) (some w) = true)
    (some_ : src.locs.isEmpty = false) (refers : refTy.bind σ.referent = some rty) {y : Place} (hy : y ∈ heldPlaces arg) :
    ∃ (tp : σ.Ty) (l : HeaderLoc) (q : Path), (y, tp) ∈ arg.typedPlaces rty ∧ src.versionPath base parent y = some q ∧
      LocSteps σ l (if l.mode.isSome then [.index "*"] else []) src.projection.isSome ty (tagsTo (some w) q) tp := by
  cases arg with
  | owned => cases hy
  | ref p ks =>
    rw [RangeSource.within, some_, Bool.false_or, Option.any_some] at within
    obtain ⟨one, _⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 within y hy)
    obtain ⟨l, _, one⟩ := List.any_eq_true.1 one
    obtain ⟨q, tp, path, at_, names⟩ := placed_path (Bool.and_eq_true_iff.1 one).2
    obtain rfl : rty = tp := Option.some.inj (refers.symm.trans at_)
    obtain rfl : y = p := List.mem_singleton.1 (show y ∈ [p] from hy)
    exact ⟨rty, l, q, List.mem_cons_self, path, names_steps laws names⟩
  | range b es ks =>
    obtain ⟨tp, l, _, q, elem, path, _, steps⟩ := within_element laws within some_ hy
    rw [refers, Option.bind_some] at elem
    refine ⟨tp, l, q, ?_, path, steps⟩
    exact List.mem_flatMap.mpr ⟨tp, by rw [elem]; exact List.mem_cons_self,
      List.mem_map.mpr ⟨y, hy, rfl⟩⟩

end Kernel.ReferentVersions
