import Whitefoot.RowActsStatements.Common
import Whitefoot.StateProof.EntriesWord
import Whitefoot.StateProof.Growing

/-! The two views of a selected length before a borrow or a read [PRE-1, MSR-1].
The physical capture and the current version must identify the same number.
An ordinary element address would instead let an update reach this word. -/

namespace Kernel.FormsProof

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store}
  {ref ver : String} {t : RefTarget} {path : SPath} {w : EntriesWord}

/-- The row reads the map's number even when the selected sequence is empty. -/
theorem selected_number {T : Type} {tc : TypeCells T} {mapTy el : T} {m : Place}
    {heap : Bool} {tag : Nat} {ps : Parts} {ks : Prelude.KeySet} {keys : List Place}
    {view : σ.Ty} (decl : σ.entriesLength view [.field "len"] = true)
    (valid : ks.valid = true) (elem : tc.elem mapTy = some el) (keyed : tc.keyed mapTy = true)
    (stored : ownedAt s m = some (.agg heap tag ps)) (fit : fitsTy tc mapTy (.agg heap tag ps) = true)
    (idx : String → Option Int) :
    let word : EntriesWord := ⟨m, ks.keys.length, keys⟩
    selectedReadPlace σ s idx view ((Sel.entries m ks).capture keys) [.field "len"] = some word.place ∧
      (ownedAt s word.map).any word.inMap = true ∧ ownedAt s word.place = some word.value := by
  obtain ⟨ofView, inside, value⟩ := StateProof.entries_word (keys := keys) decl valid elem keyed stored fit
  refine ⟨?_, ?_, value⟩
  · simp [selectedReadPlace, ofView, stored, inside, guard]
  · exact (Option.any_eq_true _ _).2 ⟨_, stored, inside⟩

/-- The two views agree on the word, though no path leads there to write. -/
theorem _root_.Kernel.NumberAt.place (n : NumberAt st v s ref t path ver w)
    (chosen : t.selected v (evalAll σ v st) = true) :
    throughReadPlace σ st v s ref t path = some w.place := by
  obtain ⟨h, ty, held, refers, actual, keys⟩ := n.physical
  have number := n.source.2
  have marked : (t.capture.isRun || !t.writable) = true := by
    rcases n.marked with run | mark
    · rw [run, Bool.true_or]
    · rw [mark, Bool.not_false, Bool.or_true]
  simp [throughReadPlace, n.immutable, marked, chosen, held, refers, actual, n.version, number, keys, n.table, guard]

/-- The source reads the number, by the path it has in the version or without one. -/
theorem read_number {src : RangeSource} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {mapPath : SPath} {u : Owned} (value : contentValue memo ver = some u)
    (leads : ∀ r, src.address σ (contentIndex memo) (v.place src.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (tyOf src.ref) (some u) path = some r →
        r.1 = w.place ∧ (some u).bind (·.at? r.2) = some w.value)
    (number : src.number σ (v.place src.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (tyOf src.ref) (tyOf ver) (some u) path mapPath = some w) :
    src.read σ v memo tyOf ver path mapPath = some (.owned w.value) := by
  simp only [RangeSource.read, value, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  split
  · next q address =>
    exact congrArg (Option.map Held.owned) (leads _ address).2
  · simp only [number, Option.bind_some]

/-- A later read takes the number from the same version and the same
selection as the physical read, including when a header saved the word. -/
theorem _root_.Kernel.NumberAt.content (n : NumberAt st v s ref t path ver w) (other : t.capture ≠ .plain)
    {ty : σ.Ty} {origin : String} {r : RefRead} {c : Cond}
    (read : st.refReadAt ty ref (path.canonical st.canon) origin { t with cond := c } = some r) :
    r.content σ v (evalAll σ v st) st.tyOf = some (.owned w.value) := by
  have no : (t.capture == .plain) = false := by simpa using other
  unfold State.refReadAt at read
  obtain ⟨ver', root, read⟩ := Option.bind_eq_some_iff.1 read
  have same : ver' = ver := Option.some.inj (root.symm.trans n.version)
  subst ver'
  simp only [no, Bool.false_eq_true, ite_false] at read
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 read
  cases Option.some.inj eq
  obtain ⟨u, value⟩ := n.present
  obtain ⟨leads, number⟩ := n.source
  rw [value] at leads number
  have src : st.rangeSource t.root (t.capture.source ref) =
      st.rangeSource t.root (t.capture.source (st.canon ref)) := by
    cases t.capture <;> simp [State.rangeSource, Capture.source, n.canonical]
  rw [← src] at leads number
  exact read_number value leads number

/-! ## The number of a run's own capture -/

/-- A view of a selection as its length has the selection's map, number and key sets. -/
theorem view_word {ty : σ.Ty} {m : Place} {es ks : List Place}
    (view : EntriesWord.ofView σ ty (.range ⟨m, true⟩ es ks) path = some w) : w = ⟨m, es.length, ks⟩ := by
  unfold EntriesWord.ofView at view
  obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
  obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
  exact (Option.some.inj view).symm

/-- A number the state finds is the number at one map: the version's own, or that of a
map in it, which a path of the target or a step of the types leads to. -/
theorem number_at_map {src : RangeSource} {base : Option Place} {parent capture : Option Held}
    {ty rootTy : Option σ.Ty} {version : Option Owned} {mapPath : SPath}
    (found : src.number σ base parent capture ty rootTy version path mapPath = some w) :
    ∃ base' parent' rootTy' version', ((∃ u, version' = some u) → ∃ u, version = some u) ∧
      src.numberAtMap σ base' parent' capture (ty.bind σ.referent) rootTy' version' path = some w := by
  unfold RangeSource.number RangeSource.numberUnder at found
  rcases StateProof.Growing.orElse_cases found with found | found
  · unfold RangeSource.numberFor at found
    split at found
    · exact ⟨_, _, _, _, id, found⟩
    · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨u, here, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨⟨_, _⟩, _, found⟩ := List.exists_of_findSome?_eq_some found
      exact ⟨_, _, _, _, fun _ => ⟨u, here⟩, found⟩
  · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨u, here, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨⟨_, _, _⟩, _, found⟩ := List.exists_of_findSome?_eq_some found
    exact ⟨_, _, _, _, fun _ => ⟨u, here⟩, found⟩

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
      have same := eq_of_beq (Bool.and_eq_true_iff.1 (StateProof.of_guard_some same)).2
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
  obtain ⟨base, parent, rootTy, version, _, at_⟩ := number_at_map found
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
            | true => rw [view_word view]; rfl
            | false =>
              obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
              exact nomatch (show (none : Option EntriesWord) = some _ from view)
          | owned _ =>
            obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
            exact nomatch (show (none : Option EntriesWord) = some _ from view)
          | ref _ _ =>
            obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.1 view
            exact nomatch (show (none : Option EntriesWord) = some _ from view)

/-- A number the state finds in the version, below the capture of a selection, is
the selection's own length [PRE-1]. -/
theorem number_range {src : RangeSource} {base : Option Place} {parent : Option Held} {m : Place}
    {es ks : List Place} {ty rootTy : Option σ.Ty} {version : Option Owned} {mapPath : SPath}
    (steps : path.isEmpty = false)
    (found : src.number σ base parent (some (.range ⟨m, true⟩ es ks)) ty rootTy version path mapPath = some w) :
    (∃ u, version = some u) ∧ ∃ t, ty.bind σ.referent = some t ∧
      EntriesWord.ofView σ t (.range ⟨m, true⟩ es ks) path = some w := by
  have atMap : ∀ {base : Option Place} {parent : Option Held} {rootTy : Option σ.Ty} {version : Option Owned},
      src.numberAtMap σ base parent (some (.range ⟨m, true⟩ es ks)) (ty.bind σ.referent) rootTy version path = some w →
      (∃ u, version = some u) ∧ ∃ t, ty.bind σ.referent = some t ∧
        EntriesWord.ofView σ t (.range ⟨m, true⟩ es ks) path = some w := by
    intro base parent rootTy version at_
    cases type : ty.bind σ.referent with
    | none =>
      rw [type] at at_
      simp [RangeSource.numberAtMap] at at_
    | some t =>
      rw [type] at at_
      cases rootTy with
      | none => simp [RangeSource.numberAtMap] at at_
      | some root =>
        cases version with
        | none => simp [RangeSource.numberAtMap] at at_
        | some u =>
          refine ⟨⟨u, rfl⟩, t, rfl, ?_⟩
          cases view : EntriesWord.ofView σ t (.range ⟨m, true⟩ es ks) path with
          | none => simp [RangeSource.numberAtMap, steps, view] at at_
          | some w' =>
            cases parent <;> simp [RangeSource.numberAtMap, steps, view, Option.bind_eq_some_iff] at at_ <;> grind
  obtain ⟨_, _, _, _, has_, at_⟩ := number_at_map found
  exact ⟨has_ (atMap at_).1, (atMap at_).2⟩

/-- No path leads from a selection to its length to write there. -/
theorem run_immutable {b : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks)) (field : String) (rest : SPath) :
    throughPlace σ st v s ref t (.field field :: rest) = none := by
  cases found : throughPlace σ st v s ref t (.field field :: rest) with
  | none => rfl
  | some p =>
    unfold throughPlace at found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, held, found⟩ := Option.bind_eq_some_iff.1 found
    cases content.symm.trans held
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨p', selected, _⟩ := Option.bind_eq_some_iff.1 found
    exact nomatch (show (none : Option Place) = some p' from selected)

/-- No path leads through a reference to a selection's length to write there. -/
theorem scalar_immutable (number : t.entriesLength = true) (other : t.capture ≠ .plain) :
    throughPlace σ st v s ref t path = none := by
  have own : ¬ (t.capture == .plain) = true := by simpa using other
  cases found : throughPlace σ st v s ref t path with
  | none => rfl
  | some p =>
    unfold throughPlace at found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    dsimp only at found
    rw [ite_eq_right own] at found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, within, _⟩ := Option.bind_eq_some_iff.1 found
    rcases Bool.or_eq_true_iff.1 (StateProof.of_guard_some within) with plain | within
    · exact absurd plain own
    · rw [heldWithin_ordinary within] at number
      cases number

/-- What finding the length of the selection `es` of the map `m` takes of the state,
beside that the reference `ref` holds the selection: that the reference is valid and
resolves, that the map has its table in the store, and that the one target the
reference selects is a run whose number the version of its root gives. Whichever root
the target has, known to the source or not, it is this version that has the number. -/
structure EntriesFacts (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ref : String) (m : Place)
    (es ks : List Place) : Prop where
  valid : referenceValid st a v ref = true
  resolves : TemporaryResolves σ st v a.store ref
  table : (ownedAt a.store m).any (EntriesWord.inMap ⟨m, es.length, ks⟩) = true
  source : ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
    t.capture.isRun = true ∧ ∀ ver, st.rootVer t.root = some ver →
      let memo := evalAll σ v st
      let src := st.rangeSource t.root (st.canon ref)
      (src.number σ (v.place t.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref)
        (st.tyOf src.ref) (st.tyOf ver) (contentValue memo ver) [.field "len"] t.path).isSome = true

/-- A field step below the selection that an act forms a reference to is its declared
length: a run has no other part a reference names but an element [PRE-1, REF-4]. -/
theorem EntriesFacts.step {a : ArrivalAt σ} {name : String} {ty : σ.Ty} {m : Place} {es ks : List Place}
    {step : SStep} (facts : EntriesFacts st a v ref m es ks)
    (formed : (Act.refPart name ref [step] ty : Act σ).formedIn st = true) (plain : ∀ i, step ≠ .index i) :
    [step] = [.field "len"] := by
  obtain ⟨t, one, run, _⟩ := facts.source
  have mem : t ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl :
      t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed
  rcases Bool.or_eq_true_iff.1 (formed.2 t mem).1 with other | declared
  · rcases Bool.or_eq_true_iff.1 other with single | offset
    · rw [run] at single
      cases single
    · cases step with
      | index i => exact absurd rfl (plain i)
      | field _ => cases offset
      | payload _ _ => cases offset
  · obtain ⟨_, _, declared⟩ := (Option.any_eq_true _ _).1 declared
    unfold StateSetting.entriesLength at declared
    exact eq_of_beq (Bool.and_eq_true_iff.1 declared).2

/-- The state finds the length of the selection a reference holds, and its place and
key sets are those the row takes from the selection itself. -/
theorem entries_found (well : st.WellFormed = true) {a : ArrivalAt σ} {name : String} {ty : σ.Ty} {m : Place}
    {es ks : List Place} (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, true⟩ es ks))
    (facts : EntriesFacts st a v ref m es ks) :
    ∃ t ver, NumberFound st a v ref [.field "len"] t ver ⟨m, es.length, ks⟩ := by
  obtain ⟨t, one, run, source⟩ := facts.source
  have mem : t ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl :
      t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed
  have canonical : st.canon (st.canon ref) = st.canon ref :=
    StateProof.Growing.canon_of_has well (StateProof.has_of_isVal formed.1.1.1.1.2)
  obtain ⟨_, made, _⟩ := (Option.any_eq_true _ _).1 (formed.2 t mem).2
  unfold State.partTarget at made
  obtain ⟨ver, version, _⟩ := Option.map_eq_some_iff.1 made
  obtain ⟨w, number⟩ := Option.isSome_iff_exists.1 (source ver version)
  simp only [State.rangeSource, canonical, content] at number
  obtain ⟨present, rty, refers, view⟩ := number_range (path := [.field "len"]) rfl number
  cases view_word view
  obtain ⟨map, stored, inside⟩ := (Option.any_eq_true _ _).1 facts.table
  have shape : t.capture.source (st.canon ref) = st.canon ref ∧ t.capture.below = [] := by
    cases cap : t.capture <;> simp [cap, Capture.isRun, Capture.mode?] at run <;> exact ⟨rfl, rfl⟩
  refine ⟨t, ver, one, facts.valid, facts.resolves, fun plain => ?_, fun no _ => ?_, ?_⟩
  · rw [plain] at run
    cases run
  · rw [run] at no
    cases no
  · refine ⟨.inl run, canonical, version, present, ⟨_, rty, content, refers, ?_, rfl⟩, facts.table,
      run_immutable content _ _, ?_⟩
    · show selectedReadPlace σ a.store _ rty (.range ⟨m, true⟩ es ks) [.field "len"] = _
      simp [selectedReadPlace, view, stored, inside, guard]
    · simp only [shape.1, shape.2, List.nil_append, State.rangeSource, canonical, content]
      exact ⟨fun r address => (nomatch (show (none : Option (Place × Path)) = some r from address)), number⟩

end Kernel.FormsProof
