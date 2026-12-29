import Whitefoot.ReadProgram.StateInputs
import Whitefoot.CallPlaces

/-! # Complete paths of the declared row (EFF-1) -/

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

private def byCat (xs : List RowEntry) (cat : Cat) :=
  (xs.filter (·.entry.cat == cat)).map fun e => (e.entry.root, e.region)

private def paths (xs : List RowEntry) (cat : Cat) :=
  ((xs.map (·.entry)).filter (·.cat == cat)).map fun e => (e.root, e.steps)

private theorem writes {inv : Inventory} (xs : List RowEntry) (ok : ∀ e ∈ xs, e.formedAt inv) :
    regionsWritten (byCat xs .writes) (paths xs .writes) = true := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have tail := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    have head := (paired (ok e (by simp))).2
    by_cases cat : e.entry.cat = .writes
    · simp [byCat, paths, cat, regionsWritten, head cat] at tail ⊢
      exact tail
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
      · simp [byCat, paths, cat, root, regionsWritten, head] at tail ⊢
        exact tail
      · simpa [byCat, paths, cat, root] using tail
    · simpa [byCat, paths, cat] using tail

/-- The boundary must retain the original row, including entries for which
a partial reading would have returned no region. -/
theorem callable_regionsRead (b : Built) (o : Outer) (prm : RowParams) (fn : String)
    (c : Callable) (bd : Boundary Ty RelClause) (found : b.callable? fn = some c)
    (complete : bd.row = c.row.map (·.entry)) (ok : ∀ e ∈ c.row, e.formedAt b.inv) :
    bd.regionsRead (chapterInput b o prm).chapterSetting fn = true := by
  unfold Boundary.regionsRead Boundary.entriesOf
  rw [complete]
  apply Bool.and_eq_true.mpr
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

end Kernel.ReadProgram
