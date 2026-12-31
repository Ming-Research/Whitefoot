module

public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.CallPlaces

/-! # Complete paths of the declared row (EFF-1) -/

@[expose] public section


namespace Kernel.ReadProgram

private theorem plain_declared {xs : List RStep} {p : SPath} (h : plainSteps xs = some p) :
    xs.map declaredStep = (p.map Sum.inl : List DeclaredStep).map some := by
  induction xs generalizing p with
  | nil => cases h; rfl
  | cons a xs ih =>
    unfold plainSteps at h
    rw [List.mapM_cons] at h
    cases a <;> simp only [bind, Option.bind, pure] at h
    all_goals try contradiction
    all_goals
      cases tail : plainSteps xs with
      | none => unfold plainSteps at tail; rw [tail] at h; contradiction
      | some ys =>
        have eq := ih tail
        unfold plainSteps at tail
        rw [tail] at h
        cases h
        exact congrArg (List.cons _) eq

/-- A successful reading preserves every step, including a segment subscript.
A suffix after a selection has to be a plain path in this representation. -/
theorem regionOf_written {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) : writtenAs r xs = true := by
  apply decide_eq_true
  induction xs generalizing t r with
  | nil => cases h; rfl
  | cons a xs ih =>
    cases a <;> simp only [regionOf] at h
    case below => contradiction
    case measure m =>
      cases xs with
      | nil => cases h; rfl
      | cons => contradiction
    all_goals try split at h
    all_goals
      first
      | obtain ⟨u, _, found⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp found
        exact congrArg (List.cons _) (ih hd)
      | obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
        exact congrArg (List.cons _) (plain_declared hp)

theorem regionOf_code {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) : r.code = some xs :=
  CallPlaces.code_of_written (regionOf_written h)

/-- The original, complete row is paired entry by entry. The count flag
belongs only to a read of the length word. No source measure step is named
"pages.len" in chapter 9. -/
def RowEntry.formedAt (inv : Inventory) (e : RowEntry) : Prop :=
  ∃ t r, regionOf inv t e.entry.steps = some r ∧ r.selection ≠ .measure "pages.len" ∧
    (e.entry.pageCount = true → e.entry.cat = .reads ∧ r.selection = .measure "len") ∧
    e.region = if e.entry.pageCount then { r with selection := .measure "pages.len" } else r

private theorem paired {inv : Inventory} {e : RowEntry} (h : e.formedAt inv) :
    writtenAs e.region.readWord e.entry.steps = true ∧
    (e.entry.cat = .writes → writtenAs e.region e.entry.steps = true) := by
  obtain ⟨t, r, found, ordinary, flag, eq⟩ := h
  have same := regionOf_written found
  cases count : e.entry.pageCount with
  | false => simp [eq, count, RowRegion.readWord, ordinary, same]
  | true =>
    obtain ⟨cat, sel⟩ := flag count
    cases r
    simp only at sel
    subst_vars
    simp [eq, count, RowRegion.readWord, cat, same]

def byCat (xs : List RowEntry) (cat : Cat) :=
  (xs.filter (·.entry.cat == cat)).map fun e => (e.entry.root, e.region)

def paths (xs : List RowEntry) (cat : Cat) :=
  ((xs.map (·.entry)).filter (·.cat == cat)).map fun e => (e.root, e.steps)

private theorem writes {inv : Inventory} (xs : List RowEntry) (ok : ∀ e ∈ xs, e.formedAt inv) :
    regionsWritten (byCat xs .writes) (paths xs .writes) = true := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have tail := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    have head := (paired (ok e (by simp))).2
    by_cases cat : e.entry.cat = .writes
    · simpa [byCat, paths, cat, regionsWritten, head cat] using tail
    · simpa [byCat, paths, cat] using tail

private theorem reads {inv : Inventory} (xs : List RowEntry) (ok : ∀ e ∈ xs, e.formedAt inv) (x : String) :
    regionsWritten ((((byCat xs .reads).filterMap fun (y, r) =>
      if y == x then some r else none).map RowRegion.readWord).map (x, ·))
      ((paths xs .reads).filter (·.1 == x)) = true := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have tail := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    have head := (paired (ok e (by simp))).1
    by_cases cat : e.entry.cat = .reads
    · by_cases root : e.entry.root = x
      · simpa [byCat, paths, cat, root, regionsWritten, head] using tail
      · simpa [byCat, paths, cat, root] using tail
    · simpa [byCat, paths, cat] using tail

/-- The boundary must retain the original row, including entries for which
a partial reading would have returned no region. -/
theorem callable_regionsRead (b : Built) (o : Outer) (prm : RowParams) (fn : String)
    (c : Callable) (bd : Boundary Ty RelClause) (found : b.callable? fn = some c)
    (complete : bd.row = c.row.map (·.entry)) (ok : ∀ e ∈ c.row, e.formedAt b.parts.inv) :
    bd.regionsRead (chapterInput b o prm).chapterSetting fn = true := by
  unfold Boundary.regionsRead Boundary.entriesOf
  rw [complete]
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro x _
    change regionsWritten ((((rowRegions b o .reads fn).filterMap fun (y, r) =>
      if y == x then some r else none).map RowRegion.readWord).map (x, ·)) _ = true
    rw [rowRegions, found]
    exact reads c.row ok x
  · change regionsWritten (rowRegions b o .writes fn) _ = true
    rw [rowRegions, found]
    exact writes c.row ok

private theorem plain_tokens (p : SPath) : stepTokens (p.map SStep.code) = p.flatMap SStep.rowTokens := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    unfold stepTokens at *
    rw [List.map_cons, List.flatMap_cons, List.flatMap_append, ih]
    cases x <;> rfl

private theorem tokens {r : RowRegion} {xs : List RStep} (code : r.code = some xs)
    (ordinary : r.selection ≠ .measure "pages.len") : r.rowTokens = some (stepTokens xs) := by
  obtain ⟨a, sel, b⟩ := r
  have both (ss : List RStep) :
      stepTokens (a.map SStep.code ++ ss ++ b.map SStep.code) =
        a.flatMap SStep.rowTokens ++ stepTokens ss ++ b.flatMap SStep.rowTokens := by
    have left := plain_tokens a
    have right := plain_tokens b
    simp only [stepTokens, List.flatMap_append] at left right ⊢
    rw [left, right]
  cases sel with
  | all => cases code
  | window x =>
    cases e : windowPart? x with
    | none => simp [RowRegion.code, e] at code
    | some w =>
      simp only [RowRegion.code, e, Option.map_some, Option.some.injEq] at code
      subst xs
      rw [both]
      unfold windowPart? at e
      split at e <;> cases e <;> rfl
  | measure m =>
    cases code
    rw [both]
    have spelling : (SRowSelection.measure m).rowTokens = some [".", m] := by
      unfold SRowSelection.rowTokens
      split <;> simp_all
    simp only [RowRegion.rowTokens, spelling]
    rfl
  | _ => cases code; rw [both]; rfl

private theorem measure_end {r : RowRegion} {xs : List RStep} {m : String}
    (h : writtenAs r xs = true) (last : xs.getLast? = some (.measure m)) :
    r.selection = .measure m ∧ r.suffix = [] := by
  have endStep := congrArg List.getLast? (of_decide_eq_true h)
  rw [List.getLast?_map, last, List.getLast?_map] at endStep
  obtain ⟨a, sel, b⟩ := r
  simp only [RowRegion.declared, List.getLast?_append, List.getLast?_map] at endStep
  cases tail : b.getLast? with
  | some s => rw [tail] at endStep; cases endStep
  | none =>
    have nil : b = [] := List.getLast?_eq_none_iff.mp tail
    subst b
    cases sel <;> cases ha : a.getLast? <;>
      simp_all [SRowSelection.declared, declaredStep]

/-- The source count and the length share a word but have different spellings.
The entry retains the count flag up to the spelling comparison. -/
theorem RowEntry.spelling {inv : Inventory} {e : RowEntry} (ok : e.formedAt inv)
    (ends : e.entry.pageCount = true → e.entry.steps.getLast? = some (.measure "len")) :
    e.region.rowTokens = some (e.entry.spell.suffixes.flatMap EffStep.rowTokens) := by
  obtain ⟨_, r, found, ordinary, _, eq⟩ := ok
  have code := regionOf_code found
  cases count : e.entry.pageCount with
  | false =>
    simp only [eq, count, Bool.false_eq_true, ↓reduceIte, Entry.spell]
    exact tokens code ordinary
  | true =>
    obtain ⟨sel, empty⟩ := measure_end (regionOf_written found) (ends count)
    simp only [RowRegion.code, sel, empty, List.map_nil, List.append_nil, Option.map_some,
      Option.some.injEq] at code
    simp only [eq, count, ↓reduceIte, Entry.spell, ← code, List.dropLast_concat,
      List.flatMap_append, RowRegion.rowTokens, empty]
    have plain := plain_tokens r.path
    unfold stepTokens at plain
    simp only [plain, List.flatMap_nil, List.append_nil]
    rfl

/-- EFF-1 on the chapter 9 entries, before consulting the state reader. -/
def EntryNames (e : Entry) : Prop :=
  RStep.measure "pages.len" ∉ e.steps ∧
    (e.pageCount = true → e.cat = .reads ∧ e.steps.getLast? = some (.measure "len"))

theorem readEntry_formed {inv : Inventory} {ps : List (String × MT)} {w : WrittenEntry} {e : RowEntry}
    (read : readEntry inv ps w = some e) (names : EntryNames e.entry) : e.formedAt inv := by
  obtain ⟨cat, x, suffix⟩ := w
  unfold readEntry at read
  obtain ⟨t, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨steps, count⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨r, found, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  have same := regionOf_written found
  refine ⟨t, r, found, ?_, fun flag => ⟨(names.2 flag).1, (measure_end same (names.2 flag).2).1⟩, rfl⟩
  intro sel
  have code := regionOf_code found
  simp only [RowRegion.code, sel, Option.map_some, Option.some.injEq] at code
  apply names.1
  change RStep.measure "pages.len" ∈ steps
  rw [← code]
  simp

/-- Requiring traversal of the original entries rules out agreement after
dropping an unread path from both the boundary and the state. -/
theorem readRow_regions (b : Built) (o : Outer) (prm : RowParams) (fn : String)
    (c : Callable) (bd : Boundary Ty RelClause) (found : b.callable? fn = some c)
    (written : List WrittenEntry) (read : written.mapM (readEntry b.parts.inv c.params) = some c.row)
    (complete : bd.row = c.row.map (·.entry)) (names : ∀ e ∈ bd.row, EntryNames e) :
    bd.regionsRead (chapterInput b o prm).chapterSetting fn = true := by
  apply callable_regionsRead b o prm fn c bd found complete
  intro e he
  have fromList : ∀ (ws : List WrittenEntry) (rs : List RowEntry),
      ws.mapM (readEntry b.parts.inv c.params) = some rs → e ∈ rs →
      ∃ w, readEntry b.parts.inv c.params w = some e := by
    intro ws
    induction ws with
    | nil => intro rs h; cases h; simp
    | cons w ws ih =>
      intro rs h mem
      rw [List.mapM_cons] at h
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rcases List.mem_cons.mp mem with eq | rest
      · exact ⟨w, eq.symm ▸ hr⟩
      · exact ih tail ht rest
  obtain ⟨_, h⟩ := fromList _ _ read he
  exact readEntry_formed h (names _ (complete.symm ▸ List.mem_map.mpr ⟨e, he, rfl⟩))

private theorem traverse_row (read : WrittenEntry → Option RowEntry) (ws : List WrittenEntry)
    (ok : (ws.map read).any (·.isNone) = false) :
    ws.mapM read = some ((ws.map read).filterMap id) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases h : read w with
    | none => simp [h] at ok
    | some e =>
      rw [List.map_cons, h, List.any_cons] at ok
      rw [List.mapM_cons, h, ih ok]
      simp [h]

/-- The reader filters failed entries but records the failure. A clean
declaration therefore supplies the whole original row, in order. -/
theorem callableAt_regionsRead (b : Built) (o : Outer) (prm : RowParams) (fn : String)
    (c : Callable) (bd : Boundary Ty RelClause) (found : b.callable? fn = some c)
    (i : Modules.Inst) (m : Modules.ModId) (f : Modules.FileId) (d : Modules.DeclView)
    (bodied : Bool) (tree : Option Tree)
    (made : callableAt b.parts i m f d bodied tree = some c) (clean : c.unread = [])
    (boundary : b.boundary? c = some bd) (names : ∀ e ∈ bd.row, EntryNames e) :
    bd.regionsRead (chapterInput b o prm).chapterSetting fn = true := by
  refine readRow_regions b o prm fn c bd found (writtenEntries d.header.row) ?_ ?_ names
  · unfold callableAt at made
    split at made
    · cases made
      apply traverse_row
      apply Bool.eq_false_iff.mpr
      intro bad
      simp only [List.map_eq_nil_iff, List.append_eq_nil_iff, bad, ↓reduceIte] at clean
      simp at clean
    · contradiction
  · unfold Built.boundary? Callable.boundary at boundary
    obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
    obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
    obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
    obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
    cases boundary
    rfl

end Kernel.ReadProgram
