module

public import Whitefoot.OwnProofs.CallCover

/-!
# The structural entries of a row through a call

A call substitutes its arguments' paths into the entries of its callee's row.
An entry whose place has parts keeps that when it is substituted
(`substituted`): the argument and the parameter have one type, except at a
range, which gives no place below its elements and is formed from an
aggregate. The proof of a call and the proof that an activation's entries
only narrow (`Narrowing.lean`) both rest on it.
-/

@[expose] public section


namespace Kernel
namespace StructuralRow

variable {Ty : Type} {val : Valuation} {store : Store} {act : ActId}

/-- A parameter's declaration is its own. -/
theorem param_decl {b : Body Ty} {x : String} {t : Ty} {mode : BindMode}
    (hd : b.boundNames.Nodup) (hp : (x, t, mode) ∈ b.params) :
    b.decl? x = some (t, mode) := by
  unfold Body.boundNames at hd
  have hn : (b.params.map Prod.fst).Nodup := (List.nodup_append.mp hd).1
  unfold Body.decl?
  clear hd
  generalize b.params = ps at hn hp ⊢
  induction ps with
  | nil => cases hp
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      simp
    · have hne : p.1 ≠ x := by
        intro he
        apply hn.1
        rw [he]
        exact List.mem_map_of_mem hm
      simpa [List.find?, hne] using ih hn.2 hm

/-- A list with a last element ends with it. -/
theorem split_last {α : Type} {es : List α} {e : α} (he : es.getLast? = some e) :
    es = es.dropLast ++ [e] := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    cases xs with
    | nil => simp at he; subst e; rfl
    | cons y ys =>
      rw [List.getLast?_cons_cons] at he
      exact congrArg (List.cons x) (ih he)

/-- Decoding a selection retains the map base, insertion order and distinctness,
including when the selected list is empty. -/
theorem selected_entries {q : Place} {code : Nat} {z : Sel} (h : entriesAt q code = some z) :
    ∃ keys : List Prelude.MapKey, Prelude.KeySet.capturedKeys code = some keys ∧
      (keys.map q.entry).Nodup ∧ z = .elems q.keyedBase (keys.map q.entry) := by
  unfold entriesAt at h
  cases hk : Prelude.KeySet.capturedKeys code with
  | none => simp [hk] at h
  | some keys =>
    simp only [hk] at h
    by_cases nd : (keys.map q.entry).Nodup
    · have eq : some (Sel.elems q.keyedBase (keys.map q.entry)) = some z := (ite_eq_left nd).symm.trans h
      exact ⟨keys, rfl, nd, (Option.some.inj eq).symm⟩
    · have eq : none = some z := (ite_eq_right nd).symm.trans h
      cases eq

/-- A one-place selection cannot be the result of a range-forming step.
This applies to both a written prefix and the argument passed. -/
theorem single_not_selection [DecidableEq Ty] {p : RPlace Ty} {q : Place} {tc : TypeCells Ty}
    (hc : concretize tc val store act p = some (.one q)) (hr : p.formsRange = true ∨ p.formsEntries = true) : False := by
  obtain ⟨r, steps⟩ := p
  simp only [RPlace.formsRange, RPlace.formsEntries] at hr
  cases hl : steps.getLast? with
  | none => simp [hl] at hr
  | some s =>
    rw [hl] at hr
    rw [split_last hl, ov_conc_snoc] at hc
    obtain ⟨sel, _, hs⟩ := Option.bind_eq_some_iff.mp hc
    cases s <;> simp at hr
    all_goals cases sel <;> simp [selStep, Option.map_eq_some_iff] at hs
    all_goals split at hs <;> try simp [Option.map_eq_some_iff] at hs
    obtain ⟨_, _, _, bad⟩ := selected_entries hs
    cases bad

theorem single_not_range [DecidableEq Ty] {p : RPlace Ty} {q : Place} {tc : TypeCells Ty}
    (hc : concretize tc val store act p = some (.one q)) (hr : p.formsRange = true) : False :=
  single_not_selection hc (.inl hr)

/-- A place's type is read on through the steps appended to it. -/
theorem placeTy_extend {b : Body Ty} {tc : TypeCells Ty} {p : RPlace Ty} {t : Ty}
    (h : b.placeTy tc p = some t) (ss : List (StepR Ty)) :
    b.placeTy tc (p.extend ss) = stepsTy tc t ss := by
  have aux (root : Option Ty) (xs : List (StepR Ty))
      (h : root.bind (fun a => stepsTy tc a xs) = some t) :
      root.bind (fun a => stepsTy tc a (xs ++ ss)) = stepsTy tc t ss := by
    cases root with
    | none => cases h
    | some a =>
      change stepsTy tc a xs = some t at h
      change stepsTy tc a (xs ++ ss) = stepsTy tc t ss
      unfold stepsTy at h ⊢
      rw [List.foldl_append, h]
  unfold Body.placeTy at h
  exact aux _ p.steps h

/-- A range is formed from an aggregate, whose type the range keeps. -/
theorem range_base {b : Body Ty} {tc : TypeCells Ty} {p : RPlace Ty} {u : Ty}
    (layout : argumentLayoutTyped tc b p = true) (type : b.placeTy tc p = some u)
    (range : p.formsRange = true ∨ p.formsEntries = true) : tc.primitive u = false := by
  unfold argumentLayoutTyped at layout
  simp only [RPlace.formsRange, RPlace.formsEntries] at range
  cases last : p.steps.getLast? with
  | none => simp [last] at range
  | some s =>
    rw [last] at range
    have atLast : p.steps[p.steps.length - 1]? = some s := by
      rw [← List.getLast?_eq_getElem?]
      exact last
    have check := List.all_eq_true.mp layout _
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atLast).1)
    have shape : p = (p.take (p.steps.length - 1)).extend [s] := by
      have eq := split_last last
      rw [List.dropLast_eq_take] at eq
      exact congrArg (fun xs => (⟨p.root, xs⟩ : RPlace Ty)) eq
    cases s <;> simp at range
    all_goals
      simp only [atLast] at check
      obtain ⟨t, ht, ok⟩ := any_witness check
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
      rw [shape, placeTy_extend ht] at type
      have eq : t = u := Option.some.inj type
      rw [← eq]
      exact ok.1

variable [DecidableEq Ty]

/-- A structural entry of the row of `cb` is structural in `b` when a call
substitutes the argument `p` of `b`, where the reference passed gives the
entry a place. -/
theorem substituted {tc : TypeCells Ty} {b cb : Body Ty} {path : RowPath} {p : RPlace Ty} {t u : Ty} {v : Held}
    {sel : Sel} {q : Place} (names : cb.boundNames.Nodup) (param : (path.param, t, BindMode.ref) ∈ cb.params)
    (layout : argumentLayoutTyped tc b p = true) (type : b.placeTy tc p = some u) (agrees : tyAgrees tc p u t = true)
    (held : v.sel? = some sel) (conc : concretize tc val store act p = some sel)
    (hq : q ∈ heldRowPlaces path (some v)) (parts : cb.structural tc path.place = true) :
    b.structural tc (path.subst p) = true := by
  have decl := param_decl names param
  have below : b.placeTy tc (path.subst p) = stepsTy tc u (path.steps.map RowStep.toStepR) := placeTy_extend type _
  have here : cb.placeTy tc path.place = stepsTy tc t (path.steps.map RowStep.toStepR) := by
    simp [Body.placeTy, RowPath.place, decl]
  unfold Body.structural at parts ⊢
  rw [below]
  rw [here] at parts
  by_cases range : p.formsRange = true ∨ p.formsEntries = true
  · have none : path.steps = [] := by
      cases v with
      | owned => cases held
      | ref x =>
        have eq : Sel.one x = sel := Option.some.inj held
        rw [← eq] at conc
        exact (single_not_selection conc range).elim
      | range base es =>
        rw [heldRowPlaces_range] at hq
        cases steps : path.steps with
        | nil => rfl
        | cons s ss => simp [steps] at hq
    rw [none]
    simp [stepsTy, range_base layout type range]
  · simp only [tyAgrees, ite_eq_right (not_or.mp range).1, ite_eq_right (not_or.mp range).2, beq_iff_eq] at agrees
    rw [agrees]
    exact parts

end StructuralRow
end Kernel
