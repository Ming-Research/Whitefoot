module

public import Whitefoot.LedPlaces
public import Whitefoot.StateProof.Edges
public import Whitefoot.StateProof.Beside
public import Whitefoot.StateProof.Selections

/-!
# The parts that steps of a type lead to

A program names a part of a value by steps of the value's type: a field, a field
of the variant it holds, an element. `TypeLeads` says that such steps lead to a path,
without the positions and the words of a layout that `walkPath` looks a slot up
by: an element is any slot of the slot sequence. Which paths they lead to depends
on the tags of the values they pass alone (`leads_congr`), so a write that
replaces no value above a path leaves the steps to it (`leads_put`).

Two such paths of one value go by the same steps as far as they go together
(`leads_split`), and none is a word of a layout or below one (`typeStep_word`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace ReferencesSelect

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-! ## Paths apart -/

theorem apart_symm {p q : Path} (h : pathsApart p q = true) : pathsApart q p = true :=
  pathsApart_iff.2 (pathsApart_iff.1 h).symm

/-- What lies apart from a path lies apart from every path below it. -/
theorem apart_below {t w : Path} (u : Path) (h : pathsApart t w = true) : pathsApart (t ++ u) w = true := by
  obtain ⟨h1, h2⟩ := pathsApart_iff.1 h
  refine pathsApart_iff.2 ⟨fun h3 => h1 ((List.prefix_append t u).trans h3), fun h3 => ?_⟩
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append t u) h3 with h4 | h4
  · exact h1 h4
  · exact h2 h4

/-- Paths that begin with paths apart do not meet. -/
theorem apart_heads {t t' q q' : Path} (h : pathsApart t t' = true) : ¬ (t ++ q) <+: (t' ++ q') := by
  intro pre
  obtain ⟨h1, h2⟩ := pathsApart_iff.1 h
  rcases List.prefix_or_prefix_of_prefix ((List.prefix_append t q).trans pre) (List.prefix_append t' q') with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-! ## One step -/

theorem typeStep_ne_nil {tag : Option Nat} {ty el : σ.Ty} {t : Path} (h : TypeStep σ tag ty t el) : t ≠ [] := by
  cases h with
  | slot k _ _ | entry k _ _ => exact slotPath_ne_nil ty k
  | _ => exact List.cons_ne_nil _ _

/-- A step of an observation is one of the type. -/
theorem typeStep_of_part {a : Owned} {ty el : σ.Ty} {o : ObservationStep} {t : Path}
    (h : ObservationStep.part σ a ty o = some (t, el)) : TypeStep σ (tagsIn a []) ty t el := by
  have tag : tagsIn a [] = a.tag? := by simp only [tagsIn, at_nil, Option.bind_some]
  rw [tag]
  cases o with
  | field f =>
    obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from h)
    cases eq
    exact .field f e.1 e.2 he
  | payload vn f =>
    simp only [ObservationStep.part] at h
    split at h
    · next vs i el' hv hf =>
      split at h
      · next c =>
        cases h
        obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 c
        exact .payload vn f vs i _ hv hf c1 (beq_iff_eq.1 c2)
      · cases h
    · cases h
  | index z =>
    simp only [ObservationStep.part] at h
    split at h
    · next el' k he _ =>
      cases h
      exact .slot k _ he
    · cases h
  | _ => simp [ObservationStep.part] at h

/-- A type with an element one of whose steps reaches a part has elements. -/
theorem part_element {a : Owned} {ty el : σ.Ty} {z : Int} {t : Path}
    (h : ObservationStep.part σ a ty (.index z) = some (t, el)) : (σ.element ty).isSome = true := by
  cases he : σ.element ty with
  | some _ => rfl
  | none => simp [ObservationStep.part, he] at h

/-- A step of a type without elements or entries reaches the part an observation
names, in every value of the tag. -/
theorem part_of_step {tag : Option Nat} {ty el : σ.Ty} {t : Path} (h : TypeStep σ tag ty t el)
    (plain : σ.element ty = none) (noEntry : σ.entry ty = none) : ∃ o : ObservationStep, ∀ a : Owned, a.tag? = tag →
      ObservationStep.part σ a ty o = some (t, el) := by
  cases h with
  | field f i _ hf => exact ⟨.field f, fun a _ => by simp [ObservationStep.part, hf]⟩
  | payload vn f vs i _ hv hf c1 c2 => exact ⟨.payload vn f, fun a ha => by simp [ObservationStep.part, hv, hf, ha, c1, c2]⟩
  | slot _ _ he => rw [plain] at he; cases he
  | entry _ _ he => rw [noEntry] at he; cases he

theorem value_of_tag (tag : Option Nat) : ∃ a : Owned, a.tag? = tag := by
  cases tag with
  | none => exact ⟨.unit, rfl⟩
  | some n => exact ⟨.agg false n .nil, rfl⟩

/-- A type with elements has no other steps. -/
theorem typeStep_slot (laws : StateLaws σ) {tag : Option Nat} {ty el : σ.Ty} {t : Path} (h : TypeStep σ tag ty t el)
    (some_ : (σ.element ty).isSome = true) :
    ∃ k, t = σ.toRelSetting.slotPath ty k ∧ σ.element ty = some el := by
  have none_ : ∀ (a : Owned) (o : ObservationStep), ObservationStep.part σ a ty o = some (t, el) →
      (∀ z, o ≠ .index z) → False := fun a o part no => by
    obtain ⟨z, eq⟩ := (step_apart laws part).2.2 some_
    exact no z eq
  cases h with
  | slot k _ he => exact ⟨k, rfl, he⟩
  | entry k _ he =>
    rw [(laws.entry_alone ty el he).1] at some_
    cases some_
  | field f i _ hf =>
    exact (none_ (.int 0 false 0) (.field f) (by simp [ObservationStep.part, hf]) (fun _ e => by cases e)).elim
  | payload vn f vs i _ hv hf c1 c2 =>
    cases tag with
    | none => cases c1
    | some n =>
      exact (none_ (.agg false n .nil) (.payload vn f) (by simp [ObservationStep.part, hv, hf, Owned.tag?, c2])
        (fun _ e => by cases e)).elim

/-- A type with entries has no other steps. -/
theorem typeStep_entry (laws : StateLaws σ) {tag : Option Nat} {ty el e : σ.Ty} {t : Path} (h : TypeStep σ tag ty t el)
    (has : σ.entry ty = some e) : ∃ k, t = σ.toRelSetting.slotPath ty k ∧ σ.entry ty = some el := by
  obtain ⟨noElement, noField, noPayload⟩ := laws.entry_alone ty e has
  cases h with
  | entry k _ he => exact ⟨k, rfl, he⟩
  | slot _ _ he => rw [noElement] at he; cases he
  | field f _ _ hf => rw [noField f] at hf; cases hf
  | payload vn f _ _ _ _ hf _ _ => rw [noPayload vn f] at hf; cases hf

/-- Two slots of a type are one or lie apart. -/
theorem slotPaths_apart (ty : σ.Ty) (k k' : Nat) :
    k = k' ∨ pathsApart (σ.toRelSetting.slotPath ty k) (σ.toRelSetting.slotPath ty k') = true := by
  by_cases eq : k = k'
  · exact .inl eq
  · refine .inr (pathsApart_iff.2 ⟨fun pre => eq ?_, fun pre => eq ?_⟩)
    · have := (List.prefix_append_right_inj (σ.slotsPath ty)).1 pre
      simpa using this
    · have := (List.prefix_append_right_inj (σ.slotsPath ty)).1 pre
      exact (by simpa using this : k' = k).symm

/-- Two steps of a type reach one part, of one type, or parts apart. -/
theorem typeStep_apart (laws : StateLaws σ) {tag : Option Nat} {ty el el' : σ.Ty} {t t' : Path}
    (h : TypeStep σ tag ty t el) (h' : TypeStep σ tag ty t' el') : (t = t' ∧ el = el') ∨ pathsApart t t' = true := by
  cases hasEntry : σ.entry ty with
  | some e =>
    obtain ⟨k, rfl, e1⟩ := typeStep_entry laws h hasEntry
    obtain ⟨k', rfl, e2⟩ := typeStep_entry laws h' hasEntry
    rcases slotPaths_apart ty k k' with rfl | apart
    · exact .inl ⟨rfl, Option.some.inj (e1.symm.trans e2)⟩
    · exact .inr apart
  | none =>
    cases he : σ.element ty with
    | none =>
      obtain ⟨a, ha⟩ := value_of_tag tag
      obtain ⟨o, part⟩ := part_of_step h he hasEntry
      obtain ⟨o', part'⟩ := part_of_step h' he hasEntry
      exact (step_apart laws (part a ha)).1 o' t' el' (part' a ha)
    | some _ =>
      obtain ⟨k, rfl, e1⟩ := typeStep_slot laws h (by rw [he]; rfl)
      obtain ⟨k', rfl, e2⟩ := typeStep_slot laws h' (by rw [he]; rfl)
      rcases slotPaths_apart ty k k' with rfl | apart
      · exact .inl ⟨rfl, Option.some.inj (e1.symm.trans e2)⟩
      · exact .inr apart

/-- A step of a type with elements reaches no word the lookup of one reads. -/
theorem typeStep_word (laws : StateLaws σ) {tag : Option Nat} {ty el : σ.Ty} {t w : Path} {a : Owned} {z : Int}
    (h : TypeStep σ tag ty t el) (some_ : (σ.element ty).isSome = true) (word : w ∈ layoutPaths σ ty a (.slot z)) :
    pathsApart t w = true := by
  obtain ⟨k, rfl, he⟩ := typeStep_slot laws h some_
  exact apart_below [k] (laws.slots_beside ty el a none z he w word)

/-! ## The steps to a path -/

/-- The first of the steps to a path. -/
theorem leads_first {tags : Path → Option Nat} {ty el : σ.Ty} {q : Path} (h : TypeLeads σ tags ty q el) :
    (q = [] ∧ ty = el) ∨ ∃ t u mid, q = t ++ u ∧ TypeStep σ (tags []) ty t mid ∧
      TypeLeads σ (fun r => tags (t ++ r)) mid u el := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons t u mid _ step rest => exact .inr ⟨t, u, mid, rfl, step, rest⟩

/-- The steps to a path pass on what is below a part. -/
theorem leads_append {tags : Path → Option Nat} {ty mid el : σ.Ty} {p q : Path} (h : TypeLeads σ tags ty p mid)
    (h' : TypeLeads σ (fun r => tags (p ++ r)) mid q el) : TypeLeads σ tags ty (p ++ q) el := by
  induction h with
  | nil tags ty => exact h'
  | cons t p mid _ step _ ih =>
    rw [List.append_assoc]
    refine .cons t (p ++ q) mid el step (ih ?_)
    simpa only [List.append_assoc] using h'

/-- Steps to a path go through those to a path above it. -/
theorem leads_split (laws : StateLaws σ) {tags : Path → Option Nat} {ty tp tq : σ.Ty} {p q : Path}
    (h : TypeLeads σ tags ty p tp) (h' : TypeLeads σ tags ty q tq) (pre : p <+: q) :
    ∃ r, q = p ++ r ∧ TypeLeads σ (fun r => tags (p ++ r)) tp r tq := by
  induction h generalizing q tq with
  | nil tags ty => exact ⟨q, rfl, h'⟩
  | cons t p mid _ step _ ih =>
    cases h' with
    | nil => exact absurd (List.append_eq_nil_iff.1 (List.prefix_nil.1 pre)).1 (typeStep_ne_nil step)
    | cons t' q mid' _ step' rest' =>
      rcases typeStep_apart laws step step' with ⟨rfl, rfl⟩ | apart
      · obtain ⟨r, rfl, way⟩ := ih rest' ((List.prefix_append_right_inj t).1 pre)
        refine ⟨r, (List.append_assoc ..).symm, ?_⟩
        simpa only [List.append_assoc] using way
      · exact absurd pre (apart_heads apart)

/-- Which paths steps lead to depends on the tags above them alone. -/
theorem leads_congr {tags tags' : Path → Option Nat} {ty el : σ.Ty} {q : Path} (h : TypeLeads σ tags ty q el)
    (same : ∀ d, d <+: q → d ≠ q → tags' d = tags d) : TypeLeads σ tags' ty q el := by
  induction h generalizing tags' with
  | nil tags ty => exact .nil tags' ty
  | cons t q mid _ step _ ih =>
    have ne := typeStep_ne_nil step
    refine .cons t q mid _ ?_ (ih fun d pre no => same (t ++ d) ((List.prefix_append_right_inj t).2 pre)
      fun eq => no (List.append_cancel_left eq))
    rw [same [] List.nil_prefix fun eq => ne (List.append_eq_nil_iff.1 eq.symm).1]
    exact step

/-- The steps a path takes in a value are steps of its type. -/
theorem leads_of_walk {idx : String → Option Int} : ∀ (p : SPath) (a : Owned) (ty tq : σ.Ty) (q : Path),
    walkPath σ idx a ty p = some (q, tq) → TypeLeads σ (tagsIn a) ty q tq
  | [], _, _, _, _, h => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _ _
  | s :: p, a, ty, tq, q, h => by
    obtain ⟨o, t, el, _, hpart, hr⟩ := walk_uncons h
    rcases hr with ⟨c, r, hc, hwalk, rfl⟩ | ⟨_, rfl, rfl⟩
    · refine .cons t r el tq (typeStep_of_part hpart) (leads_congr (leads_of_walk p c el tq r hwalk) fun d _ _ => ?_)
      simp only [tagsIn, rel_at?_append, hc, Option.bind_some]
    · have := TypeLeads.cons (tags := tagsIn a) q [] tq tq (typeStep_of_part hpart) (.nil _ _)
      rwa [List.append_nil] at this

theorem tagsIn_below {a c : Owned} {t : Path} (h : a.at? t = some c) : (fun r => tagsIn a (t ++ r)) = tagsIn c := by
  funext r
  simp only [tagsIn, rel_at?_append, h, Option.bind_some]

theorem tagsAt_owned {s : Store} {b : Place} {w : Owned} (h : ownedAt s b = some w) : tagsAt s b = tagsIn w := by
  funext r
  show (ownedAt s ⟨b.root, b.path ++ r⟩).bind _ = _
  rw [ownedAt_suffix, h]
  rfl

theorem tagsAt_below (s : Store) (b : Place) (p : Path) : (fun r => tagsAt s b (p ++ r)) = tagsAt s (b.below p) := by
  funext r
  simp only [tagsAt, Place.below, List.append_assoc]

/-! ## After a change of the store -/

/-- A change of the store at a place leaves the tag of each value it does not
replace. -/
theorem tag_put {s t : Store} {p d : Place} {h : Option Held} (put : s.put p h = some t)
    (off : p.covers d = false) : (ownedAt t d).bind Owned.tag? = (ownedAt s d).bind Owned.tag? := by
  by_cases over : d.covers p = true
  · obtain ⟨r, path⟩ := p
    obtain ⟨r', path'⟩ := d
    obtain ⟨root, u, hu⟩ := covers_iff.1 over
    simp only at root hu
    subst root hu
    cases u with
    | nil =>
      rw [List.append_nil, covers_self] at off
      cases off
    | cons i rest =>
      cases path' with
      | nil =>
        obtain ⟨x, v, v', _, hr, hx, ht⟩ := put_part put
        have e1 : ownedAt s ⟨r, []⟩ = some v := by simp [ownedAt, Store.get?, hr]
        have e2 : ownedAt t ⟨r, []⟩ = some v' := by
          rw [ht]
          simp [ownedAt, Store.get?, Store.root?_setRoot_self]
        rw [e1, e2, Option.bind_some, Option.bind_some, (setAt_shape hx).1]
      | cons j path' =>
        obtain ⟨x, v, v', _, hr, hx, ht⟩ := put_part put
        obtain ⟨c, c', h1, h2, h3⟩ := setAt_above (j :: path') i rest v v' x hx
        have e1 : ownedAt s ⟨r, j :: path'⟩ = some c := by simp [ownedAt, Store.get?, hr, h1]
        have e2 : ownedAt t ⟨r, j :: path'⟩ = some c' := by
          rw [ht]
          simp [ownedAt, Store.get?, Store.root?_setRoot_self, h2]
        rw [e1, e2, Option.bind_some, Option.bind_some, (setAt_shape h3).1]
  · rw [ownedAt_put put (by rw [Place.overlaps, off, Bool.false_or]; exact Bool.eq_false_iff.2 over)]

/-- A change of the store at a place that is not above another leaves the steps
to that one. -/
theorem leads_put {s t : Store} {p b : Place} {h : Option Held} {ty el : σ.Ty} {q : Path} (put : s.put p h = some t)
    (off : p.covers (b.below q) = true → p = b.below q) (way : TypeLeads σ (tagsAt s b) ty q el) :
    TypeLeads σ (tagsAt t b) ty q el := by
  refine leads_congr way fun d pre ne => tag_put put (Bool.eq_false_iff.2 fun over => ne ?_)
  have above : (b.below d).covers (b.below q) = true :=
    covers_iff.2 ⟨rfl, (List.prefix_append_right_inj b.path).2 pre⟩
  obtain ⟨r1, p1⟩ := covers_iff.1 over
  obtain ⟨r2, p2⟩ := covers_iff.1 above
  have eq := off (covers_iff.2 ⟨r2.trans r1, p1.trans p2⟩)
  rw [eq] at p1
  have same : b.path ++ d = b.path ++ q := p2.eq_of_length (Nat.le_antisymm p2.length_le p1.length_le)
  exact List.append_cancel_left same

end ReferencesSelect
end DescribeProof
end Kernel
