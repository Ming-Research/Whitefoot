module

public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.CallPlaces

/-! # Complete paths of the declared row (EFF-1) -/

@[expose] public section


namespace Kernel.ReadProgram

private theorem inl_declared : ∀ p : SPath, p.flatMap (fun a => [(Sum.inl a : DeclaredStep)]) = p.map Sum.inl
  | [] => rfl
  | _ :: p => congrArg (List.cons _) (inl_declared p)

theorem declared_under (sel : SRowSelection) (r : RowRegion) :
    (under sel r).declared = sel.declared ++ r.declared := by
  obtain ⟨path, here, suffix, rest⟩ := r
  unfold under
  split
  · next whole =>
    cases (show here = .whole from whole)
    simp [RowRegion.declared, RowRegion.after, DeclaredStep.declared, SRowSelection.declared, List.flatMap_append,
      List.flatMap_map, inl_declared]
  · simp [RowRegion.declared, RowRegion.after, DeclaredStep.declared, List.flatMap_append,
      List.flatMap_map, inl_declared]

/-- A successful reading preserves every step, including a segment subscript. -/
theorem regionOf_written {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) : writtenAs r xs = true := by
  apply decide_eq_true
  induction xs generalizing t r with
  | nil => cases h; rfl
  | cons a xs ih =>
    have step {x : SStep} (one : declaredStep a = some (.inl x))
        (h : (((l3Step inv t a).bind fun u => regionOf inv u xs).map fun r => { r with path := x :: r.path }) = some r) :
        (a :: xs).map declaredStep = r.declared.map some := by
      obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨u, _, found⟩ := Option.bind_eq_some_iff.mp found
      rw [List.map_cons, ih found, one]
      rfl
    have selects {sel : SRowSelection} (one : [declaredStep a] = sel.declared.map some)
        (taken : (if xs.isEmpty then some ({ path := [], selection := sel } : RowRegion)
          else ((l3Step inv t a).bind fun u => regionOf inv u xs).map (under sel)) = some r) :
        (a :: xs).map declaredStep = r.declared.map some := by
      split at taken
      · next empty =>
        cases List.isEmpty_iff.mp empty
        cases taken
        show [declaredStep a] = _
        rw [one]
        exact congrArg _ (List.append_nil _).symm
      · obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp taken
        obtain ⟨u, _, found⟩ := Option.bind_eq_some_iff.mp found
        rw [declared_under, List.map_append, ← ih found, ← one]
        rfl
    cases a with
    | below => cases h
    | field f => exact step rfl h
    | payload v f => exact step rfl h
    | index i =>
      simp only [regionOf] at h
      split at h
      · exact selects (sel := .segment i) rfl h
      · exact step rfl h
    | measure m =>
      simp only [regionOf] at h
      split at h
      · next empty =>
        cases List.isEmpty_iff.mp empty
        cases h
        rfl
      · cases h
    | part w => exact selects (sel := .window (partWord w)) rfl h
    | page i => exact selects (sel := .page i) rfl h
    | range lo hi => exact selects (sel := .interval lo hi) rfl h

/-- No step follows a measure. -/
theorem regionOf_ends {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) (m : String) : .measure m ∉ xs.dropLast := by
  induction xs generalizing t r with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have after {f : RowRegion → RowRegion}
          (h : (((l3Step inv t a).bind fun u => regionOf inv u (b :: xs)).map f) = some r) :
          .measure m ∉ (b :: xs).dropLast := by
        obtain ⟨d, found, _⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨u, _, found⟩ := Option.bind_eq_some_iff.mp found
        exact ih found
      rw [List.dropLast_cons_cons, List.mem_cons, not_or]
      cases a with
      | below => cases h
      | measure => cases h
      | field f => exact ⟨nofun, after h⟩
      | payload v f => exact ⟨nofun, after h⟩
      | index i =>
        refine ⟨nofun, ?_⟩
        simp only [regionOf] at h
        split at h
        · exact after (f := under (.segment i)) h
        · exact after h
      | part w => exact ⟨nofun, after (f := under (.window (partWord w))) h⟩
      | page i => exact ⟨nofun, after (f := under (.page i)) h⟩
      | range lo hi => exact ⟨nofun, after (f := under (.interval lo hi)) h⟩

theorem regionOf_code {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) : r.code = some xs :=
  CallPlaces.code_of_written (regionOf_written h)

/-- No selection of a region is the spelling of a page count, which chapter 9
has by the word that stores it. -/
def Ordinary (r : RowRegion) : Prop :=
  r.selection ≠ .measure "pages.len" ∧ ∀ x ∈ r.rest, x.1 ≠ .measure "pages.len"

/-- The original, complete row is paired entry by entry. The count flag
belongs only to a read of the length word. No source measure step is named
"pages.len" in chapter 9. -/
def RowEntry.formedAt (inv : Inventory) (e : RowEntry) : Prop :=
  ∃ t r, regionOf inv t e.entry.steps = some r ∧ Ordinary r ∧ (e.entry.pageCount = true → e.entry.cat = .reads) ∧
    e.region = if e.entry.pageCount then r.select pageCounted else r

private theorem word_counted {sel : SRowSelection} (ordinary : sel ≠ .measure "pages.len") :
    (pageCounted sel).word = sel ∧ sel.word = sel := by
  cases sel with
  | measure m =>
    have other : m ≠ "pages.len" := fun e => ordinary (by rw [e])
    by_cases e : m = "len"
    · subst e; exact ⟨rfl, rfl⟩
    · simp [pageCounted, SRowSelection.word, e, other]
  | _ => exact ⟨rfl, rfl⟩

private theorem read_word {r : RowRegion} (ordinary : Ordinary r) :
    (r.select pageCounted).readWord = r ∧ r.readWord = r := by
  obtain ⟨path, sel, suffix, rest⟩ := r
  have here := word_counted ordinary.1
  have all : ∀ l : List (SRowSelection × SPath), (∀ x ∈ l, x.1 ≠ .measure "pages.len") →
      (l.map fun x => (pageCounted x.1, x.2)).map (fun x => (x.1.word, x.2)) = l ∧
        l.map (fun x => (x.1.word, x.2)) = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons x l ih =>
      intro h
      have one := word_counted (h x List.mem_cons_self)
      have more := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, more.1, more.2, one.1, one.2, and_self]
  have tail := all rest ordinary.2
  simp only [RowRegion.readWord, RowRegion.select, here.1, here.2, tail.1, tail.2, and_self]

private theorem paired {inv : Inventory} {e : RowEntry} (h : e.formedAt inv) :
    writtenAs e.region.readWord e.entry.steps = true ∧
    (e.entry.cat = .writes → writtenAs e.region e.entry.steps = true) := by
  obtain ⟨t, r, found, ordinary, flag, eq⟩ := h
  have same := regionOf_written found
  have word := read_word ordinary
  cases count : e.entry.pageCount with
  | false =>
    rw [count] at eq
    rw [show e.region = r from eq, word.2]
    exact ⟨same, fun _ => same⟩
  | true =>
    rw [count] at eq
    rw [show e.region = r.select pageCounted from eq, word.1]
    exact ⟨same, fun writes => absurd ((flag count).symm.trans writes) (by decide)⟩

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

private theorem tokens_cons (a : RStep) (xs : List RStep) :
    stepTokens (a :: xs) = stepTokens [a] ++ stepTokens xs := by
  simp [stepTokens, List.flatMap_append]

private theorem path_tokens (p : SPath) (xs : List RStep) :
    stepTokens (p.map SStep.code ++ xs) = p.flatMap SStep.rowTokens ++ stepTokens xs := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [List.map_cons, List.cons_append, tokens_cons, ih, List.flatMap_cons, List.append_assoc]
    cases x <;> rfl

/-- What a selection that chapter 9 has is written as. -/
private theorem selection_tokens {sel : SRowSelection} {xs : List RStep} (code : sel.code = some xs)
    (ordinary : sel ≠ .measure "pages.len") (row : ∀ p, sel ≠ .reached p) : sel.rowTokens = some (stepTokens xs) := by
  cases sel with
  | all => cases code
  | reached p => exact absurd rfl (row p)
  | window x =>
    obtain ⟨w, part, rfl⟩ := Option.map_eq_some_iff.mp code
    unfold windowPart? at part
    split at part <;> cases part <;> rfl
  | measure m =>
    cases code
    have other : m ≠ "pages.len" := fun e => ordinary (by rw [e])
    unfold SRowSelection.rowTokens
    split <;> simp_all [stepTokens, RStep.spell, EffStep.rowTokens]
  | _ => cases code; rfl

/-- The selections of a region a row writes: none is a page count, and none the
part a body reaches. -/
private def Written (ds : List DeclaredStep) : Prop :=
  ∀ sel, (.inr sel : DeclaredStep) ∈ ds → sel ≠ .measure "pages.len" ∧ ∀ p, sel ≠ .reached p

private theorem region_tokens : ∀ {ds : List DeclaredStep} {xs : List RStep}, stepsCode ds = some xs → Written ds →
    regionTokens ds = some (stepTokens xs)
  | [], _, code, _ => by cases code; rfl
  | .inl s :: ds, _, code, ok => by
    obtain ⟨ys, tail, rfl⟩ := Option.map_eq_some_iff.mp code
    have ih := region_tokens tail fun sel h => ok sel (List.mem_cons_of_mem _ h)
    show (regionTokens ds).map _ = _
    rw [ih, tokens_cons]
    cases s <;> rfl
  | .inr sel :: ds, _, code, ok => by
    obtain ⟨here, one, code⟩ := Option.bind_eq_some_iff.mp code
    obtain ⟨ys, tail, rfl⟩ := Option.map_eq_some_iff.mp code
    have ih := region_tokens tail fun sel h => ok sel (List.mem_cons_of_mem _ h)
    have first := selection_tokens one (ok sel List.mem_cons_self).1 (ok sel List.mem_cons_self).2
    show (sel.rowTokens.bind fun here => (regionTokens ds).map (here ++ ·)) = _
    rw [first, ih]
    simp [stepTokens, List.flatMap_append]

/-- Selections that take no step are written with no token. -/
private theorem no_tokens : ∀ {ds : List DeclaredStep}, stepsCode ds = some [] →
    regionTokens (ds.map (Sum.map id pageCounted)) = some []
  | [], _ => rfl
  | .inl s :: ds, tail => by
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp tail
    cases e
  | .inr sel :: ds, tail => by
    obtain ⟨here, h1, code⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨zs, rest, e⟩ := Option.map_eq_some_iff.mp code
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
    have whole : sel = .whole := by
      cases sel with
      | whole => rfl
      | window p | reached p =>
        obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h1
        cases e
      | _ => cases h1
    subst whole
    show (some []).bind (fun here => (regionTokens (ds.map (Sum.map id pageCounted))).map (here ++ ·)) = _
    rw [no_tokens rest]
    rfl

/-- A region that ends at a measure is written with the page count at its end,
where it is one. -/
private theorem counted_tokens : ∀ {ds : List DeclaredStep} {xs : List RStep}, stepsCode ds = some xs → Written ds →
    xs.getLast? = some (.measure "len") → (∀ m, .measure m ∉ xs.dropLast) →
    regionTokens (ds.map (Sum.map id pageCounted)) = some (stepTokens xs.dropLast ++ [".", "pages", ".", "len"])
  | [], _, code, _, last, _ => by cases code; cases last
  | d :: ds, xs, code, ok, last, inner => by
    have more : Written ds := fun sel h => ok sel (List.mem_cons_of_mem _ h)
    have one {a : RStep} {ys : List RStep} (here : (∃ s : SStep, d = .inl s) ∨ ∃ sel, d = .inr sel)
        (eq : xs = a :: ys) (tail : stepsCode ds = some ys) (plain : ∀ m, a ≠ .measure m)
        (first : ∀ t : List DeclaredStep, ∀ zs, regionTokens t = some zs →
          regionTokens (Sum.map id pageCounted d :: t) = some (stepTokens [a] ++ zs)) :
        regionTokens ((d :: ds).map (Sum.map id pageCounted)) =
          some (stepTokens xs.dropLast ++ [".", "pages", ".", "len"]) := by
      subst eq
      cases ys with
      | nil => exact absurd (Option.some.inj last) (plain "len")
      | cons b ys =>
        rw [List.getLast?_cons_cons] at last
        have ih := counted_tokens tail more last fun m h => inner m (by
          rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ h)
        rw [List.map_cons, first _ _ ih, List.dropLast_cons_cons, tokens_cons a (b :: ys).dropLast, List.append_assoc]
    cases d with
    | inl s =>
      obtain ⟨ys, tail, eq⟩ := Option.map_eq_some_iff.mp code
      refine one (.inl ⟨s, rfl⟩) eq.symm tail (by cases s <;> exact nofun) fun t zs h => ?_
      show (regionTokens t).map _ = _
      rw [h]
      cases s <;> rfl
    | inr sel =>
      obtain ⟨here, h1, code⟩ := Option.bind_eq_some_iff.mp code
      obtain ⟨ys, tail, eq⟩ := Option.map_eq_some_iff.mp code
      have kept (a : RStep) (single : here = [a]) (plain : ∀ m, a ≠ .measure m) (same : pageCounted sel = sel) :
          regionTokens ((.inr sel :: ds).map (Sum.map id pageCounted)) =
            some (stepTokens xs.dropLast ++ [".", "pages", ".", "len"]) := by
        refine one (.inr ⟨sel, rfl⟩) (a := a) (ys := ys) (by rw [← eq, single]; rfl) tail plain fun t zs h => ?_
        show ((pageCounted sel).rowTokens.bind fun here => (regionTokens t).map (here ++ ·)) = _
        rw [same, selection_tokens h1 (ok sel List.mem_cons_self).1 (ok sel List.mem_cons_self).2, h, single]
        rfl
      cases sel with
      | whole =>
        cases h1
        cases eq
        have ih := counted_tokens tail more last inner
        show (some []).bind (fun here => (regionTokens (ds.map (Sum.map id pageCounted))).map (here ++ ·)) = _
        rw [ih]
        rfl
      | all => cases h1
      | reached p => exact absurd rfl ((ok _ List.mem_cons_self).2 p)
      | measure m =>
        cases h1
        cases ys with
        | cons b ys => exact absurd (by rw [← eq]; exact List.mem_cons_self) (inner m)
        | nil =>
          rw [← eq] at last
          cases last
          cases eq
          have ended := no_tokens tail
          show (some [".", "pages", ".", "len"]).bind (fun here =>
            (regionTokens (ds.map (Sum.map id pageCounted))).map (here ++ ·)) = _
          rw [ended]
          rfl
      | window p =>
        obtain ⟨w, _, e⟩ := Option.map_eq_some_iff.mp h1
        exact kept (.part w) e.symm nofun rfl
      | interval lo hi => exact kept (.range lo hi) (Option.some.inj h1).symm nofun rfl
      | page i => exact kept (.page i) (Option.some.inj h1).symm nofun rfl
      | segment i => exact kept (.index i) (Option.some.inj h1).symm nofun rfl

theorem after_select (h : SRowSelection → SRowSelection) (r : RowRegion) :
    (r.select h).after = r.after.map (Sum.map id h) := by
  have path : ∀ p : SPath, ((p.map Sum.inl : List DeclaredStep)).map (Sum.map id h) = p.map Sum.inl := by
    intro p
    rw [List.map_map]
    rfl
  unfold RowRegion.after RowRegion.select
  rw [List.map_cons, List.map_append, path]
  refine congrArg (List.cons _) (congrArg (HAppend.hAppend _) ?_)
  dsimp only
  induction r.rest with
  | nil => rfl
  | cons x l ih =>
    show (Sum.inr (h x.1) :: (x.2.map Sum.inl ++
        (l.map fun x => (h x.1, x.2)).flatMap fun x => Sum.inr x.1 :: x.2.map Sum.inl) : List DeclaredStep) =
      (Sum.inr x.1 :: (x.2.map Sum.inl ++ l.flatMap fun x => Sum.inr x.1 :: x.2.map Sum.inl) :
        List DeclaredStep).map (Sum.map id h)
    rw [ih, List.map_cons, List.map_append, path] <;> rfl

/-- Reading a source path gives no part as a body reaches it. -/
theorem regionOf_parts {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) (p : String) : (.inr (.reached p) : DeclaredStep) ∉ r.after := by
  intro mem
  have there : some (.inr (.reached p) : DeclaredStep) ∈ xs.map declaredStep := by
    rw [of_decide_eq_true (regionOf_written h)]
    exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_cons_self⟩))
  obtain ⟨a, _, is_⟩ := List.mem_map.mp there
  cases a <;> simp [declaredStep] at is_

private theorem selection_after {r : RowRegion} {sel : SRowSelection} (h : (.inr sel : DeclaredStep) ∈ r.after) :
    sel = r.selection ∨ ∃ x ∈ r.rest, sel = x.1 := by
  have path : ∀ p : SPath, (.inr sel : DeclaredStep) ∉ (p.map Sum.inl : List DeclaredStep) := by
    intro p h
    obtain ⟨_, _, e⟩ := List.mem_map.mp h
    cases e
  rcases List.mem_cons.mp h with h | h
  · exact .inl (Sum.inr.inj h)
  rcases List.mem_append.mp h with h | h
  · exact absurd h (path _)
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with h | h
  · exact .inr ⟨x, hx, Sum.inr.inj h⟩
  · exact absurd h (path _)

/-- The source count and the length share a word but have different spellings.
The entry retains the count flag up to the spelling comparison. -/
theorem RowEntry.spelling {inv : Inventory} {e : RowEntry} (ok : e.formedAt inv)
    (ends : e.entry.pageCount = true → e.entry.steps.getLast? = some (.measure "len")) :
    e.region.rowTokens = some (e.entry.spell.suffixes.flatMap EffStep.rowTokens) := by
  obtain ⟨_, r, found, ordinary, _, eq⟩ := ok
  obtain ⟨ys, code, steps⟩ := Option.map_eq_some_iff.mp (regionOf_code found)
  have written : Written r.after := by
    intro sel h
    refine ⟨?_, fun p e => regionOf_parts found p (e ▸ h)⟩
    rcases selection_after h with rfl | ⟨x, hx, rfl⟩
    · exact ordinary.1
    · exact ordinary.2 x hx
  cases count : e.entry.pageCount with
  | false =>
    simp only [eq, count, Bool.false_eq_true, ↓reduceIte, Entry.spell]
    show (regionTokens r.after).map _ = _
    rw [region_tokens code written, Option.map_some, ← path_tokens, steps]
    rfl
  | true =>
    have last := ends count
    have inner := regionOf_ends found
    simp only [eq, count, ↓reduceIte, Entry.spell]
    have some_ : ys ≠ [] := by
      rintro rfl
      rw [← steps, List.append_nil, List.getLast?_map] at last
      cases h : r.path.getLast? with
      | none => rw [h] at last; cases last
      | some s => rw [h] at last; cases s <;> cases last
    have last : ys.getLast? = some (.measure "len") := by
      rw [← steps, List.getLast?_append] at last
      cases h : ys.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) some_
      | some y =>
        rw [h] at last
        exact last
    have cut : e.entry.steps.dropLast = r.path.map SStep.code ++ ys.dropLast := by
      rw [← steps, List.dropLast_append_of_ne_nil some_]
    have tokens := counted_tokens code written last fun m h => inner m (by
      rw [cut]; exact List.mem_append_right _ h)
    show (regionTokens (r.select pageCounted).after).map _ = _
    rw [after_select, tokens, Option.map_some, cut]
    show some (r.path.flatMap SStep.rowTokens ++ _) = _
    rw [← List.append_assoc, ← path_tokens, List.flatMap_append]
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
  have none_ : (.inr (.measure "pages.len") : DeclaredStep) ∉ r.after := by
    intro mem
    have there : some (.inr (.measure "pages.len") : DeclaredStep) ∈ steps.map declaredStep := by
      rw [of_decide_eq_true (regionOf_written found)]
      exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_cons_self⟩))
    obtain ⟨a, listed, is_⟩ := List.mem_map.mp there
    apply names.1
    cases a <;> simp [declaredStep] at is_
    subst is_
    exact listed
  refine ⟨t, r, found, ⟨fun e => none_ (e ▸ List.mem_cons_self), fun x hx e => none_ ?_⟩,
    fun flag => (names.2 flag).1, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x, hx, e ▸ List.mem_cons_self⟩))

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
