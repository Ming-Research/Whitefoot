module

public import Whitefoot.OwnProofs.SlotOfFit
public import Whitefoot.StateProof.Basics
public import Whitefoot.StateProof.Growing

/-! # The readonly number table of a keyed selection -/

@[expose] public section


namespace Kernel.StateProof

variable {σ : StateSetting}

/-- The fixed table of a map that fits supplies exactly the number
selected by a valid KeySet. This uses no element of the selection, so
also applies to a capture of zero entries [PRE-1, MSR-1]. -/
theorem entries_word {T : Type} {tc : TypeCells T} {t el : T} {s : Store} {m : Place}
    {heap : Bool} {tag : Nat} {ps : Parts} {ks : Prelude.KeySet} {keys : List Place}
    {view : σ.Ty} (decl : σ.entriesLength view [.field "len"] = true)
    (valid : ks.valid = true) (elem : tc.elem t = some el) (keyed : tc.keyed t = true)
    (stored : ownedAt s m = some (.agg heap tag ps))
    (fit : fitsTy tc t (.agg heap tag ps) = true) :
    let w : EntriesWord := ⟨m, ks.keys.length, keys⟩
    EntriesWord.ofView σ view ((Sel.entries m ks).capture keys) [.field "len"] = some w ∧
    w.inMap (.agg heap tag ps) = true ∧ ownedAt s w.place = some w.value := by
  unfold Prelude.KeySet.valid at valid
  have bound : ks.keys.length < 2 ^ 64 := (of_decide_eq_true (Bool.and_eq_true_iff.1 valid).1).2.2.1
  obtain ⟨cap, slots, rfl, _⟩ := keyed_fit_except (ex := []) fit rfl elem keyed
  have number : (Owned.agg heap tag (RowKept.mapParts cap slots)).at? [Layout.lengths, ks.keys.length] =
      some (.int 64 false ks.keys.length) := rfl
  have table : (Owned.agg heap tag (RowKept.mapParts cap slots)).at? [Layout.lengths] =
      some (.keyed (.nil (.map true))) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [EntriesWord.ofView, decl, Sel.entries, Sel.capture, Place.keyedBase, bound]
    rfl
  · simp [EntriesWord.inMap, table, number, EntriesWord.value]
  · change ownedAt s ⟨m.root, m.path ++ [Layout.lengths, ks.keys.length]⟩ = _
    rw [ownedAt_suffix, stored]
    exact number

/-! ## The key sets of a number -/

variable {path : SPath} {w : EntriesWord}

/-- A view of a selection as its length has the selection's map, number and key sets. -/
theorem view_word {ty : σ.Ty} {m : Place} {es ks : List Place}
    (view : EntriesWord.ofView σ ty (.range ⟨m, none⟩ es ks) path = some w) : w = ⟨m, es.length, ks⟩ := by
  unfold EntriesWord.ofView at view
  obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
  obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
  exact (Option.some.inj view).symm

/-- A number the state finds is the number at one map: the version's own, or that of a
map in it, which a path of the target or a step of the types leads to. -/
theorem number_at_map {src : RangeSource} {base : Option Place} {parent capture : Option Held}
    {ty rootTy : Option σ.Ty} {version : Option Owned} {mapPath : SPath}
    (found : src.number σ base parent capture ty rootTy version path mapPath = some w) :
    ∃ src' base' parent' rootTy' version', ((∃ u, version' = some u) → ∃ u, version = some u) ∧
      RangeSource.numberAtMap src' σ base' parent' capture (ty.bind σ.referent) rootTy' version' path = some w := by
  unfold RangeSource.number RangeSource.numberUnder at found
  rcases Growing.orElse_cases found with found | found
  · unfold RangeSource.numberFor at found
    split at found
    · exact ⟨_, _, _, _, _, id, found⟩
    · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨u, here, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨⟨_, _⟩, _, found⟩ := List.exists_of_findSome?_eq_some found
      exact ⟨_, _, _, _, _, fun _ => ⟨u, here⟩, found⟩
  · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨u, here, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨⟨_, _, _⟩, _, found⟩ := List.exists_of_findSome?_eq_some found
    exact ⟨_, _, _, _, _, fun _ => ⟨u, here⟩, found⟩

/-- A number recovered from a saved reference has the key sets of that reference. -/
theorem saved_keys {base : Option Place} {parent : Option Held} {ty : Option σ.Ty} {h : Held}
    (found : EntriesWord.saved σ base parent ty h = some w) : h.selectors = w.keys := by
  unfold EntriesWord.saved at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  cases h with
  | owned _ => exact nomatch (show (none : Option EntriesWord) = some w from found)
  | range _ _ _ => exact nomatch (show (none : Option EntriesWord) = some w from found)
  | ref q ks =>
    cases parent with
    | some cap =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
      cases Option.some.inj found
      have same := eq_of_beq (Bool.and_eq_true_iff.1 (of_guard_some same)).2
      exact (congrArg Held.selectors same).symm
    | none =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      try dsimp only at found
      split at found
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        cases Option.some.inj found
        rfl
      · cases found

/-- A number the state finds has the key sets of the capture it is found by [REF-2]. -/
theorem number_keys {src : RangeSource} {base : Option Place} {parent capture : Option Held}
    {ty rootTy : Option σ.Ty} {version : Option Owned} {mapPath : SPath}
    (found : src.number σ base parent capture ty rootTy version path mapPath = some w) :
    (capture.map Held.selectors).getD [] = w.keys := by
  obtain ⟨src, base, parent, rootTy, version, _, at_⟩ := number_at_map found
  cases capture with
  | none => simp [RangeSource.numberAtMap] at at_
  | some h =>
    cases type : ty.bind σ.referent with
    | none => simp [RangeSource.numberAtMap, type] at at_
    | some t =>
      rw [type] at at_
      show h.selectors = w.keys
      cases steps : path.isEmpty with
      | true =>
        cases saved : EntriesWord.saved σ base parent rootTy h with
        | none => simp [RangeSource.numberAtMap, steps, saved] at at_
        | some w' =>
          have same : w' = w := by
            simp [RangeSource.numberAtMap, steps, saved, Option.bind_eq_some_iff] at at_
            grind
          exact same ▸ saved_keys saved
      | false =>
        cases view : EntriesWord.ofView σ t h path with
        | none => simp [RangeSource.numberAtMap, steps, view] at at_
        | some w' =>
          have same : w' = w := by
            cases parent <;> simp [RangeSource.numberAtMap, steps, view, Option.bind_eq_some_iff] at at_ <;> grind
          subst same
          cases h with
          | range b es ks =>
            obtain ⟨m, keyed⟩ := b
            cases keyed with
            | none => rw [view_word view]; rfl
            | some _ =>
              obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
              exact nomatch (show (none : Option EntriesWord) = some _ from view)
          | owned _ =>
            obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
            exact nomatch (show (none : Option EntriesWord) = some _ from view)
          | ref _ _ =>
            obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
            exact nomatch (show (none : Option EntriesWord) = some _ from view)

/-- A number recovered from a saved reference is what that reference has. -/
theorem saved_held {base : Option Place} {parent : Option Held} {ty : Option σ.Ty} {h : Held}
    (found : EntriesWord.saved σ base parent ty h = some w) : h = w.held := by
  unfold EntriesWord.saved at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  cases h with
  | owned _ => exact nomatch (show (none : Option EntriesWord) = some w from found)
  | range _ _ _ => exact nomatch (show (none : Option EntriesWord) = some w from found)
  | ref q ks =>
    cases parent with
    | some cap =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
      cases Option.some.inj found
      exact (eq_of_beq (Bool.and_eq_true_iff.1 (of_guard_some same)).2).symm
    | none =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      try dsimp only at found
      split at found
      · obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
        cases Option.some.inj found
        exact congrArg (fun d => Held.ref d ks) (eq_of_beq (Bool.and_eq_true_iff.1 (of_guard_some same)).2)
      · cases found

/-- A number the state finds is read through a reference that has it, or as the length of
the selection it is the number of. -/
theorem number_capture {src : RangeSource} {base : Option Place} {parent capture : Option Held}
    {ty rootTy : Option σ.Ty} {version : Option Owned} {mapPath : SPath}
    (found : src.number σ base parent capture ty rootTy version path mapPath = some w) :
    (path = [] ∧ capture = some w.held) ∨
      (path = [.field "len"] ∧ ∃ es, capture = some (.range ⟨w.map, none⟩ es w.keys)) := by
  obtain ⟨src, base, parent, rootTy, version, _, at_⟩ := number_at_map found
  cases capture with
  | none => simp [RangeSource.numberAtMap] at at_
  | some h =>
    cases type : ty.bind σ.referent with
    | none => simp [RangeSource.numberAtMap, type] at at_
    | some t =>
      rw [type] at at_
      cases steps : path.isEmpty with
      | true =>
        cases saved : EntriesWord.saved σ base parent rootTy h with
        | none => simp [RangeSource.numberAtMap, steps, saved] at at_
        | some w' =>
          have same : w' = w := by
            simp [RangeSource.numberAtMap, steps, saved, Option.bind_eq_some_iff] at at_
            grind
          subst same
          exact .inl ⟨List.isEmpty_iff.1 steps, congrArg some (saved_held saved)⟩
      | false =>
        cases view : EntriesWord.ofView σ t h path with
        | none => simp [RangeSource.numberAtMap, steps, view] at at_
        | some w' =>
          have same : w' = w := by
            cases parent <;> simp [RangeSource.numberAtMap, steps, view, Option.bind_eq_some_iff] at at_ <;> grind
          subst same
          unfold EntriesWord.ofView at view
          obtain ⟨_, declared, view⟩ := Option.bind_eq_some_iff.1 view
          have declared : σ.entriesLength t path = true := of_guard_some declared
          unfold StateSetting.entriesLength at declared
          refine .inr ⟨eq_of_beq (Bool.and_eq_true_iff.1 declared).2, ?_⟩
          split at view
          · next es _ _ =>
            obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
            cases Option.some.inj view
            exact ⟨es, rfl⟩
          · cases view

end Kernel.StateProof
