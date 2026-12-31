import Fixtures.StateReadings

/-!
# The page selector, read apart from a field

A paged container's `pages` is no field: `p.pages[k]` selects page `k` and
`p.pages.len` is the page count [TYPE-10]. One function here borrows a page,
names one in its effect row and reads the page count of one type, and the
conditions on its places, its rows and its types hold together. The altered
readings after it are each refused.

The setting has pages of four elements. Its values store a length, a head and
a capacity, and any lengths are among them, so a page count that is read off a
stored word is wrong at some value.
-/

namespace PageSelectors

open Kernel

/-! ## The function -/

/-- Its lines. -/
def lines : List String := [
  "fn page_count(p: &Paged<u64>, k: u64) -> result: u64 reads(p.len), reads(p.pages[k]) {",
  "  let page = &p^.pages[k];",
  "  let n = p^.pages.len;",
  "  return n;",
  "}"
]

/-- The items of its derivation tree, as a literal. -/
def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))

/-- Its source. -/
def src : Source := readSource (.node "program" (CTree.toTreeList items))

-- The text derives a tree of one function.
#guard src.fns.map (·.name) == ["page_count"]

/-! ## The setting -/

def word : MT := .owned (.int 64 false)
def pagedTy : Ty := Ty.prelude "Paged" [.int 64 false]
def paged : MT := .owned pagedTy
def pagedRef : MT := .ref (.one pagedTy)

/-- The run of elements a page is, and a reference to it [REF-4]. -/
def page : MT := .owned (Ty.prelude "Run" [.int 64 false])
def pageRef : MT := .ref (.run false (.int 64 false))

/-- The number a value stores at a descriptor word. -/
def stored (w : Owned) (i : Nat) : Option Nat :=
  match w.at? [i] with
  | some (.int 64 false z) => if 0 ≤ z then some z.toNat else none
  | _ => none

theorem stored_word {w : Owned} {i n : Nat} (h : stored w i = some n) : w.at? [i] = some (.int 64 false n) := by
  unfold stored at h
  split at h
  · rename_i z hz
    by_cases hp : 0 ≤ z
    · rw [ite_eq_left hp] at h
      cases h
      rw [hz, Int.toNat_of_nonneg hp]
    · rw [ite_eq_right hp] at h
      exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A window's subscript: the offset counted from the head, around the
capacity [WIN-1]. -/
def around : Subscript := { injective := true, reads := true, slot := fun h c i => (h + i) % c }

/-- The cells of the types here: `paged` alone has pages, of four elements. -/
def cells : TypeCells MT where
  copy _ := true
  dropStatus _ := .allowed
  fields _ := []
  variants _ := []
  elem t := if t = paged ∨ t = page then some word else none
  window t := decide (t = paged)
  subscript _ := around
  rangeKind _ := some .contiguous
  pageSize t := if t = paged then 4 else 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive _ := false
  scalar _ v := v.isInt 64 false
  releaseAction _ := false
  word := word
  size _ := none
  noValue _ := false

/-- The measures and the types, `field` giving a type's fields. -/
def relWith (field : MT → String → Option (Nat × MT)) : RelSetting :=
  { secondCaseRelSetting with
    field := field
    referent := fun (t : MT) => if t = pagedRef then some paged else if t = pageRef then some page else none
    element := cells.elem
    slot := fun _ _ _ => none
    hasMeasure := fun (t : MT) m => decide (t = paged) && ["len", "cap", "head", "pages.len"].contains m
    measure := fun (t : MT) m w =>
      if t = paged then
        if m == "len" then (stored w Layout.len).map Int.ofNat
        else if m == "cap" then (stored w Layout.cap).map Int.ofNat
        else if m == "head" then (stored w Layout.head).map Int.ofNat
        else if m == "pages.len" then (stored w Layout.len).map fun n => Int.ofNat (pageCount (cells.pageSize t) n)
        else none
      else none }

/-- A paged value stores its three words; any other type is the second
case's. -/
def typed (w : Owned) (t : MT) : Bool :=
  if t = paged then (stored w Layout.len).isSome && (stored w Layout.head).isSome && (stored w Layout.cap).isSome
  else secondCaseTyped w t

/-- The slots of page `k`: those of the offsets it holds below the length
[REF-4]. -/
def pageSlots (w : Owned) (sel : SRowSelection) (idx : String → Option Int) : Option (List Nat) :=
  match sel with
  | .page i => do
    let n ← stored w Layout.len
    let h ← stored w Layout.head
    let c ← stored w Layout.cap
    let k ← idx i
    return (offsets (k.toNat * 4) (min ((k.toNat + 1) * 4) n)).map (around.slot h c)
  | _ => none

/-- The setting, `field` giving a type's fields. Below `p` its row reads what
the function's does. -/
def settingWith (field : MT → String → Option (Nat × MT)) : StateSetting :=
  { secondCaseStateSetting with
    toRelSetting := relWith field
    typed := typed
    rangeCells := some cells
    apply := fun _ _ => none
    measureFacts := fun _ _ _ _ => []
    rowPaths := fun fn x =>
      if fn == "page_count" && x == "p" then
        [{ path := [], selection := .measure "len" }, { path := [], selection := .page "k" }]
      else []
    rowWrites := fun _ => []
    rowSlots := fun _ w sel idx => pageSlots w sel idx
    rowOp := fun _ => none
    component := fun f => [f]
    theoryContra := fun _ => false
    theorySup := fun _ _ => none }

abbrev setting : StateSetting := settingWith fun _ _ => none

instance (field : MT → String → Option (Nat × MT)) : DecidableEq (settingWith field).Ty := inferInstanceAs (DecidableEq MT)

/-- A paged value of a length and a capacity, its elements left out. -/
def value (len cap head : Nat) : Owned :=
  .agg false 0 (.full (u64V len) (.full (u64V cap) (.full (u64V head) (.full (.agg false 0 .nil) .nil))))

-- Lengths of a page or less, of two pages and of none are all of the type, and
-- five elements in room for eight make a count that no word stores.
#guard [value 5 8 0, value 4 8 3, value 0 8 0, value 9 16 1].all fun w => setting.typed w paged
#guard [value 5 8 0, value 4 8 3, value 0 8 0, value 9 16 1].map (setting.measure paged "pages.len") ==
  [some 2, some 1, some 0, some 3]
#guard ["len", "cap", "head"].map (fun m => setting.measure paged m (value 5 8 0)) == [some 5, some 8, some 0]

/-! ## The rows and the reading -/

/-- The rows' parameters. They run neither a page's borrow nor a page count,
so they give no answer at any step here. -/
def prm : RowParams where
  operation := fun _ _ _ => .error "no operation"
  callee := fun _ _ => .unresolved "no call"
  release := fun _ _ _ => []
  step := fun _ _ => none
  outcome := fun _ _ => .error "no propagation"

/-- The type of each binding. -/
def rootTy (b : String) : Option MT :=
  if b == "p" then some pagedRef
  else if b == "k" || b == binderName "n" [1] then some word
  else if b == binderName "page" [0] then some pageRef
  else none

/-- The type of an expression, a page's place having `place` and its borrow
`borrow`. -/
def exprTyWith (place borrow : Option MT) (e : Tree) : Option MT :=
  match e.tokens.map (·.text) with
  | ["&", "p", "^", ".", "pages", "[", "k", "]"] => borrow
  | ["p", "^", ".", "pages", "[", "k", "]"] => place
  | ["p", "^", ".", "pages", ".", "len"] | ["k"] | ["n"] => some word
  | _ => none

def contract : Contract := { params := ["p", "k"], result := "result", requires := [], ensures := [] }

/-- The reading over a setting, with those types of a page's place and
borrow. -/
def readingWith (field : MT → String → Option (Nat × MT)) (place borrow : Option MT) :
    SourceStateParams (settingWith field) where
  entry := fun f =>
    if f.name == "page_count" then
      some { fn := "page_count", params := [("p", pagedRef, true), ("k", word, false)], contract, ctx := {} }
    else none
  declared := fun name =>
    if name == "page_count" then some { params := ["p", "k"], contract, resultTy := word } else none
  litTy := fun
    | .int 64 false _ => some word
    | _ => none
  exprTy := fun _ _ e => exprTyWith place borrow e
  refOf := fun (t : MT) => if t = page then some pageRef else none
  stateOf := fun _ => none
  headerInvariants := fun _ _ => []
  localInvariant := fun _ _ => none
  separation := fun _ _ => none
  rowReading := fun _ _ _ => none

/-- The reading. -/
def reading : SourceStateParams setting := readingWith (fun _ _ => none) (some page) (some pageRef)

/-- The type of a page. -/
def pageTy (t : MT) : Option MT := if t = paged then some page else none

/-- The type each type node of the signature names. -/
def typeAt (n : Tree) : Option MT := if n.tokens.map (·.text) == ["u64"] then some word else some paged

theorem pageTypes : PageTypes (σ := setting) pageTy := by
  intro (t : MT) (u : MT) h
  unfold pageTy at h
  by_cases ht : t = paged
  · rw [ite_eq_left ht] at h
    cases h
    subst ht
    exact ⟨word, by decide +kernel, by decide +kernel⟩
  · rw [ite_eq_right ht] at h
    exact absurd h (by simp)

/-! ## The three conditions hold together -/

theorem typingFacts : TypingFacts (σ := setting) src prm reading typeAt (fun _ => rootTy) [] pageTy where
  pages := pageTypes
  signatures := by decide +kernel
  expressions := by decide +kernel
  borrows := by decide +kernel
  passed := by decide +kernel
  rows := by decide +kernel
  objects := by decide +kernel
  noOther := by decide +kernel
  single := by decide +kernel

/-- The types of the reading are the function's. -/
theorem types_read : TypesRead src prm reading := by
  refine TypesRead.of_facts typingFacts (fun _ => rfl) (fun _ h => absurd h List.not_mem_nil) (fun _ _ h => ?_) (fun _ h => ?_)
    (fun ty h => ?_) (fun _ _ _ _ _ h => ?_)
  · exact absurd (show (none : Option MT) = some _ from h) (by simp)
  · exact absurd (show (none : Option MT) = some _ from h) (by simp)
  · have e : some word = some ty := h
    cases e
    show typed (.int 64 false 1) word = true
    decide +kernel
  · exact absurd (show (none : Option Owned) = some _ from h) (by simp)

/-- What `StepsSelect` asks of rows that answer nothing, of a place that is a
binding whole, one page or a page count. -/
def silentSteps (σ : StateSetting) (t : σ.Ty) : List Tree → Bool
  | [] => true
  | [s, u] => pageStep σ t s && ((σ.field t "pages").isNone && (!hasNode u.kids "range_tail" &&
      match u.kids with
      | [.leaf _, .leaf f] => f.text == "len"
      | .leaf _ :: .node _ _ :: _ => true
      | _ => false))
  | _ => false

theorem steps_of_silent {σ : StateSetting} {t : σ.Ty} :
    ∀ {steps : List Tree}, silentSteps σ t steps = true → StepsSelect prm src σ t steps
  | [], _ => trivial
  | [_], h => by exact absurd h (by simp [silentSteps])
  | _ :: _ :: _ :: _, h => by exact absurd h (by simp [silentSteps])
  | [s, u], h => by
    unfold silentSteps at h
    obtain ⟨selects, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨none_, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨one, h⟩ := Bool.and_eq_true_iff.mp h
    rw [StepsSelect, ite_eq_left selects]
    refine ⟨Option.isNone_iff_eq_none.mp none_, rfl, ?_⟩
    rw [PagesSelect.eq_def]
    dsimp only
    split
    · rename_i f heq
      rw [heq] at h
      exact ⟨eq_of_beq h, rfl, rfl, fun _ e => absurd (show (none : Option MeasureRead) = some _ from e) (by simp)⟩
    · refine ⟨⟨by simpa using one, rfl⟩, fun _ e => absurd (show (none : Option Subscript) = some _ from e) (by simp), ?_⟩
      exact trivial
    · rename_i first second
      split at h
      · rename_i heq
        exact absurd heq (first _ _)
      · rename_i heq
        exact absurd heq (second _ _ _ _)
      · exact absurd h (by simp)

/-- What `PlaceSelects` asks of those rows, decided. -/
def silentPlace (f : SourceFn) (x : SPos × Tree) : Bool :=
  match x.2.kids with
  | [a] =>
    match a.kids with
    | [p] =>
      match placeBase? f x.1 p with
      | some (b, held, steps) =>
        match baseTy setting rootTy b held with
        | some t => silentSteps setting t steps
        | none => false
      | none => true
    | _ => true
  | _ => true

theorem silent : (src.fns.all fun f => (typedExprs f).all (silentPlace f)) = true := by decide +kernel

/-- The rows and the setting select the same places of the function. -/
theorem places_read : PlacesRead src prm reading := by
  refine PlacesRead.of_places (rootTy := fun _ => rootTy) (fun _ => rfl) pageTypes
    (fun f hf => gives_of_givesB (List.all_eq_true.mp typingFacts.expressions f hf)) ?_ (fun _ _ _ => rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun _ => ⟨fun _ => none, fun _ gone => (List.filterMap_eq_nil_iff.2 fun _ _ => rfl).symm⟩) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (noDescriptors (fun _ => rfl))
  intro f hf x hx p hp b held steps base
  have h := List.all_eq_true.mp (List.all_eq_true.mp silent f hf) x hx
  unfold silentPlace at h
  rw [hp] at h
  have h' : (match placeBase? f x.1 p with
    | some (b, held, steps) =>
      match baseTy setting rootTy b held with
      | some t => silentSteps setting t steps
      | none => false
    | none => true) = true := h
  rw [base] at h'
  have h'' : (match baseTy setting rootTy b held with
    | some t => silentSteps setting t steps
    | none => false) = true := h'
  cases ht : baseTy setting rootTy b held with
  | none => rw [ht] at h''; exact Bool.noConfusion h''
  | some t => rw [ht] at h''; exact ⟨t, rfl, steps_of_silent h''⟩

/-- The slots the setting gives page `k` are those the cells do, at every
length. -/
theorem page_slots (idx : String → Option Int) (k : Nat) (hk : idx "k" = some (k : Int)) :
    SlotsGiven setting cells paged (.page "k") idx fun _ n _ =>
      offsets (k * cells.pageSize paged) (min ((k + 1) * cells.pageSize paged) n) := by
  intro w hw
  have hw' : ((stored w Layout.len).isSome && (stored w Layout.head).isSome && (stored w Layout.cap).isSome) = true := by
    have h : typed w paged = true := hw
    unfold typed at h
    rwa [ite_eq_left rfl] at h
  obtain ⟨h₁, hc⟩ := Bool.and_eq_true_iff.mp hw'
  obtain ⟨hn, hh⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
  refine ⟨n, h, c, stored_word hn, stored_word hh, stored_word hc, ?_⟩
  have size : cells.pageSize paged = 4 := by decide +kernel
  show pageSlots w (.page "k") idx = _
  simp only [pageSlots, hn, hh, hc, hk, size, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.toNat_natCast]
  rfl

/-- What the kernel decides of the declaration. -/
theorem declaration : (src.decls.all fun d => (readFn d).name == "page_count" &&
    decide (writtenEffects d "writes" = []) &&
    decide (writtenEffects d "reads" = [("p", [".", "len"]), ("p", [".", "pages", "[", "k", "]"])]) &&
    (writtenRanges d).isEmpty) = true := by decide +kernel

theorem functions : (src.fns.all fun f => f.name == "page_count" && (calledFns prm src f).isEmpty) = true := by
  decide +kernel

theorem calls_none {a b : String} : ¬ SourceCalls prm src a b := by
  rintro ⟨f, hf, _, hb⟩
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp functions f hf)).2
  rw [List.isEmpty_iff.mp h] at hb
  exact absurd hb List.not_mem_nil

/-- The setting's rows are the function's, its entry `reads(p.pages[k])` among
them. -/
theorem rows_read : RowsRead src prm reading where
  writes := by
    intro d hd _
    have h := List.all_eq_true.mp declaration d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.2]
    rfl
  reads := by
    intro d hd _ x
    have h := List.all_eq_true.mp declaration d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.2, eq_of_beq h.1.1.1]
    by_cases hx : x = "p"
    · subst hx
      decide +kernel
    · have apart : ("p" == x) = false := beq_eq_false_iff_ne.mpr fun e => hx e.symm
      have apart' : (x == "p") = false := beq_eq_false_iff_ne.mpr hx
      have none_ : setting.rowPaths "page_count" x = [] := by
        show (if ("page_count" == "page_count" && x == "p") = true then _ else []) = []
        rw [apart', Bool.and_false]
        rfl
      rw [none_]
      simp [apart]
  placed := by
    intro f hf sig he x r h
    have hn : f.name = "page_count" := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp functions f hf)).1
    have he' : (if (f.name == "page_count") = true then
        some ({ fn := "page_count", params := [("p", pagedRef, true), ("k", word, false)], contract, ctx := {} } :
          EntrySig setting) else none) = some sig := he
    rw [hn, ite_eq_left (beq_self_eq_true _)] at he'
    cases he'
    have h' : r ∈ setting.rowPaths f.name x := h.resolve_left fun e => absurd e List.not_mem_nil
    rw [hn] at h'
    have h'' : r ∈ if ("page_count" == "page_count" && x == "p") = true then
        [({ path := [], selection := .measure "len" } : RowRegion), { path := [], selection := .page "k" }] else [] := h'
    by_cases hx : x = "p"
    · subst hx
      rw [ite_eq_left (by decide)] at h''
      refine ⟨("p", pagedRef, true), List.mem_cons_self, rfl, rfl, paged, by decide +kernel, ?_⟩
      rcases List.mem_cons.mp h'' with rfl | h''
      · refine ⟨by decide +kernel, trivial, fun base hb => ?_⟩
        cases hb
        exact ⟨rfl, trivial⟩
      · cases List.mem_singleton.mp h''
        refine ⟨by decide +kernel, trivial, fun base hb => ?_⟩
        cases hb
        exact ⟨⟨cells, rfl, by decide +kernel, rfl, page_slots⟩, fun _ _ => trivial⟩
    · have apart : (x == "p") = false := beq_eq_false_iff_ne.mpr hx
      rw [apart, Bool.and_false, ite_eq_right (by decide)] at h''
      exact absurd h'' List.not_mem_nil
  source := fun _ _ => rfl
  ranges := by
    intro d hd _ sig he
    have h := List.all_eq_true.mp declaration d hd
    simp only [Bool.and_eq_true] at h
    rw [List.isEmpty_iff.mp h.2]
    have he' : (if ((readFn d).name == "page_count") = true then
        some ({ fn := "page_count", params := [("p", pagedRef, true), ("k", word, false)], contract, ctx := {} } :
          EntrySig setting) else none) = some sig := he
    rw [ite_eq_left h.1.1.1] at he'
    cases he'
    rfl
  component := by
    intro f _ g
    show g ∈ [f.name] ↔ _
    rw [List.mem_singleton]
    refine ⟨Or.inl, fun h => h.elim id fun ⟨there, _⟩ => ?_⟩
    cases there with
    | single c => exact absurd c calls_none
    | tail _ c => exact absurd c calls_none
  entered := fun _ _ _ _ => by
    rw [invariantPositions_none (σ := setting) (fun _ => rfl), invariantPositions_none (σ := setting) (fun _ => rfl)]
  called := fun _ _ _ _ => by
    rw [invariantPositions_none (σ := setting) (fun _ => rfl), invariantPositions_none (σ := setting) (fun _ => rfl)]
  atParameters := by
    intro d _ _ sig _
    refine ⟨fun x _ c k h => ?_, fun g _ x _ c k h => ?_⟩
    all_goals
      rw [invariantPositions_none (σ := setting) (fun _ => rfl)] at h
      exact absurd h List.not_mem_nil
  supplied := by
    intro info d hd hn
    have hd' : (if (info.callee == "page_count") = true then
        some ({ params := ["p", "k"], contract, resultTy := word } : DeclaredFn setting) else none) = some d := hd
    by_cases e : info.callee = "page_count"
    · rw [e] at hn
      have there : (src.fn? "page_count").isSome = true := by decide +kernel
      rw [hn] at there
      exact absurd there (by decide)
    · rw [ite_eq_right (by simpa using e)] at hd'
      exact absurd hd' (by simp)
  inPlace := by
    intro _ _ _ _ _ _ _ dc _ _ _ declared runs _
    obtain ⟨_, _, resolved, _⟩ := declaredCall_operation declared runs
    unfold resolveCall at resolved
    split at resolved <;> cases resolved

/-- The conditions on the places, the rows and the types hold of one reading of
a source that borrows a page, names a page in its effect row and reads the page
count, all of one type [TYPE-10]. -/
theorem selector_read : PlacesRead src prm reading ∧ RowsRead src prm reading ∧ TypesRead src prm reading :=
  ⟨places_read, rows_read, types_read⟩

/-! ## Altered readings of a page's place

Each holds of every setting, source and rows with the property it names. -/

section Refused

variable {prm : RowParams} {src : Source} {σ : StateSetting} {t : σ.Ty} {rest : List Tree}

private def pages : Tree := .node "psuffix" [wordLeaf ".", wordLeaf "pages"]
private def len : Tree := .node "psuffix" [wordLeaf ".", wordLeaf "len"]
private def at_ (i : String) : Tree := .node "psuffix" [wordLeaf "[", .node "atom" [wordLeaf i], wordLeaf "]"]

private theorem pages_selects (h : pagedAt σ t = true) : pageStep σ t pages = true := by
  show (("pages" == "pages") && pagedAt σ t) = true
  rw [h]
  rfl

private theorem selected (h : pagedAt σ t = true) (steps : StepsSelect prm src σ t (pages :: rest)) :
    σ.field t "pages" = none ∧ prm.step src pages = none ∧ PagesSelect prm src σ t rest := by
  rwa [StepsSelect, ite_eq_left (pages_selects h)] at steps

private theorem selects_pages (h : pagedAt σ t = true) (field : σ.field t "pages" = none)
    (step : prm.step src pages = none) (after : PagesSelect prm src σ t rest) :
    StepsSelect prm src σ t (pages :: rest) := by
  rw [StepsSelect, ite_eq_left (pages_selects h)]
  exact ⟨field, step, after⟩

/-- A setting that gives a paged type a field `pages`. -/
theorem field_refused (h : pagedAt σ t = true) {x : Nat × σ.Ty} (field : σ.field t "pages" = some x) :
    ¬ StepsSelect prm src σ t (pages :: rest) := by
  intro steps
  rw [(selected h steps).1] at field
  exact absurd field (by simp)

/-- Rows that give the selector a field's position. -/
theorem position_refused (h : pagedAt σ t = true) {i : Nat} (position : prm.step src pages = some i) :
    ¬ StepsSelect prm src σ t (pages :: rest) := by
  intro steps
  rw [(selected h steps).2.1] at position
  exact absurd position (by simp)

/-- Rows that read the length of a page by the word that stores the
container's. -/
theorem length_refused (h : pagedAt σ t = true) {i : String} {path : List Nat}
    (word : prm.measure src len = some (.word path)) : ¬ StepsSelect prm src σ t [pages, at_ i, len] := by
  intro steps
  have run := (selected h steps).2.2
  have after : PageSelects prm src σ t [len] := (show _ ∧ _ ∧ PageSelects prm src σ t [len] from run).2.2
  have own : _ ∧ _ ∧ _ ∧ ∀ how, prm.measure src len = some how → how = .elements := after
  exact absurd (own.2.2.2 _ word) (by simp)

/-- Rows that give an element of a page a subscript cell, by which it would be
the container's element. -/
theorem cell_refused (h : pagedAt σ t = true) {i j : String} {sub : Subscript}
    (cell : prm.subscript src (at_ j) = some sub) : ¬ StepsSelect prm src σ t [pages, at_ i, at_ j] := by
  intro steps
  have run := (selected h steps).2.2
  have after : PageSelects prm src σ t [at_ j] := (show _ ∧ _ ∧ PageSelects prm src σ t [at_ j] from run).2.2
  have none_ : prm.subscript src (at_ j) = none := (show (prm.subscript src (at_ j) = none ∧ _) ∧ _ from after).1.1
  rw [none_] at cell
  exact absurd cell (by simp)

end Refused

/-- Rows that read the page count off the word that stores the length: five
elements are in two pages. -/
theorem count_refused {prm : RowParams} (word : prm.measure src len = some (.word [Layout.len])) :
    ¬ StepsSelect prm src setting paged [pages, len] := by
  intro steps
  have count : _ ∧ _ ∧ _ ∧ ∀ how, prm.measure src len = some how →
      how ≠ .elements ∧ MeasureSelects setting paged MeasureCell.pageCount.name how := (selected (by decide +kernel) steps).2.2
  obtain ⟨_, _, each⟩ := (count.2.2.2 _ word).2
  obtain ⟨z, stores, counts⟩ := each (value 5 8 0) (by decide +kernel)
  have five : (value 5 8 0).at? [Layout.len] = some (.int 64 false 5) := by decide +kernel
  have two : setting.measure paged "pages.len" (value 5 8 0) = some 2 := by decide +kernel
  have hz : z = 5 := by
    have e := stores.symm.trans five
    cases e
    rfl
  have hz' : z = 2 := Option.some.inj (counts.symm.trans two)
  omega

/-! ## The word a measure is read from -/

/-- The length of a container is read from its first word. -/
theorem length_word : MeasureSelects setting paged "len" (.word [Layout.len]) := by
  refine ⟨by decide, by decide +kernel, fun w fits => ?_⟩
  have fits : typed w paged = true := fits
  unfold typed at fits
  rw [ite_eq_left rfl, Bool.and_eq_true, Bool.and_eq_true] at fits
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 fits.1.1
  refine ⟨n, stored_word hn, ?_⟩
  show (if paged = paged then
      if ("len" == "len") = true then (stored w Layout.len).map Int.ofNat
      else if ("len" == "cap") = true then (stored w Layout.cap).map Int.ofNat
      else if ("len" == "head") = true then (stored w Layout.head).map Int.ofNat
      else if ("len" == "pages.len") = true then
        (stored w Layout.len).map fun n => Int.ofNat (pageCount (cells.pageSize paged) n)
      else none
    else none) = some (n : Int)
  rw [ite_eq_left rfl, ite_eq_left (by decide), hn]
  rfl

/-- Rows that take the page count of the length that word stores, at the type's page length,
read what the setting counts. -/
theorem count_read {prm : RowParams} (selector : prm.step src pages = none) (step : prm.step src len = none)
    (count : prm.measure src len = some (.pages [Layout.len] (cells.pageSize paged))) :
    StepsSelect prm src setting paged [pages, len] := by
  refine selects_pages (by decide +kernel) (by decide +kernel) selector ?_
  show "len" = "len" ∧ ([] : List Tree) = [] ∧ prm.step src len = none ∧ ∀ how, prm.measure src len = some how →
    how ≠ .elements ∧ MeasureSelects setting paged MeasureCell.pageCount.name how
  refine ⟨rfl, rfl, step, fun how e => ?_⟩
  rw [count] at e
  cases e
  refine ⟨by simp, by simp, by decide +kernel, fun w fits => ?_⟩
  have fits : typed w paged = true := fits
  unfold typed at fits
  rw [ite_eq_left rfl, Bool.and_eq_true, Bool.and_eq_true] at fits
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 fits.1.1
  refine ⟨n, stored_word hn, ?_⟩
  show (if paged = paged then
      if ("pages.len" == "len") = true then (stored w Layout.len).map Int.ofNat
      else if ("pages.len" == "cap") = true then (stored w Layout.cap).map Int.ofNat
      else if ("pages.len" == "head") = true then (stored w Layout.head).map Int.ofNat
      else if ("pages.len" == "pages.len") = true then
        (stored w Layout.len).map fun n => Int.ofNat (pageCount (cells.pageSize paged) n)
      else none
    else none) = some (pageCount (cells.pageSize paged) n : Int)
  rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide), hn]
  rfl

/-- Changing only the path to the whole container loses the length word. -/
theorem length_empty_refused : ¬ MeasureSelects setting paged "len" (.word []) :=
  fun selects => selects.1 rfl

/-- A setting that takes a whole number for its own length. -/
def ownLength : StateSetting :=
  { setting with
    hasMeasure := fun (t : MT) m => decide (t = word) && m == "len"
    measure := fun _ _ w => match w with
      | .int 64 false z => some z
      | _ => none }

/-- At a `u64`, the empty path reads the value itself, which is the measure of
that setting. -/
theorem whole_read (z : Int) : ownLength.hasMeasure word "len" = true ∧
    (Owned.int 64 false z).at? [] = some (.int 64 false z) ∧
    ownLength.measure word "len" (.int 64 false z) = some z := ⟨by decide +kernel, rfl, rfl⟩

/-- It is still no word of the value, as a place whose measure is read has the
word below it. -/
theorem whole_refused : ¬ MeasureSelects ownLength word "len" (.word []) := fun selects => selects.1 rfl

/-! ## Altered types of a page -/

/-- Whether an expression is the place `p^.pages[k]`. -/
def isPage (f : SourceFn) (x : SPos × Tree) : Bool :=
  match x.2 with
  | .node "expr" [.node "atom" [.node "place" ks]] =>
    decide (placeParts f x.1 (.node "place" ks) = some ("p", true, [.field "pages", .index "*"]))
  | _ => false

theorem borrows_page : (src.fns.any fun f => f.name == "page_count" && (typedExprs f).any (isPage f)) = true := by
  decide +kernel

/-- The type of a page's place is the one the map gives. -/
private theorem reached_page {σ : StateSetting} (pageTy : σ.Ty → Option σ.Ty) {t : σ.Ty}
    (select : selectsPage σ t (.field "pages") = true) (i : String) :
    reachedPath pageTy t [.field "pages", .index i] = (pageTy t).bind some := by
  rw [reachedPath.eq_def]
  dsimp only
  exact ite_eq_left select

/-- A true reading gives a page's place a type, and one of the container's
elements. -/
theorem page_typed {field : MT → String → Option (Nat × MT)} {place borrow : Option MT}
    (types : TypesRead src prm (readingWith field place borrow)) : ∃ t : MT, place = some t ∧ cells.elem t = some word := by
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp borrows_page
  obtain ⟨hn, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨⟨pos, e⟩, hx, hp⟩ := List.any_eq_true.mp h
  unfold isPage at hp
  split at hp
  · rename_i ks heq
    have heq' : e = placeExpr (.node "place" ks) := heq
    subst heq'
    have entry : (readingWith field place borrow).entry f = some
        { fn := "page_count", params := [("p", pagedRef, true), ("k", word, false)], contract, ctx := {} } := by
      show (if (f.name == "page_count") = true then _ else none) = _
      rw [ite_eq_left hn]
    have unmeasured : measured? prm src (.node "place" ks) = none := by
      unfold measured?
      cases namedLast? (.node "place" ks) <;> rfl
    obtain ⟨pageTy, pages, t, reached, given⟩ :=
      types.parameter_place hf entry List.mem_cons_self hx unmeasured
        (entriesBorrow?_unkeyed (fun _ => rfl) _) (of_decide_eq_true hp)
    have through : reachedTy (σ := settingWith field) pageTy (some pagedRef) true [.field "pages", .index "*"] =
        (pageTy paged).bind some := by
      show ((settingWith field).referent pagedRef).bind _ = _
      have base : (settingWith field).referent pagedRef = some paged := by
        show (if pagedRef = pagedRef then some paged else if pagedRef = pageRef then some page else none) = some paged
        rw [ite_eq_left rfl]
      rw [base]
      have select : selectsPage (settingWith field) paged (.field "pages") = true := by
        show (("pages" == "pages") && decide (0 < cells.pageSize paged)) = true
        decide +kernel
      exact reached_page pageTy select "*"
    rw [through] at reached
    have ht : pageTy paged = some t := by
      cases hu : pageTy paged with
      | none => rw [hu] at reached; exact absurd reached (by simp)
      | some u => rw [hu] at reached; exact reached
    obtain ⟨el, h₁, h₂⟩ := pages paged t ht
    have paged_el : cells.elem paged = some word := by decide +kernel
    have same : some el = some word := h₁.symm.trans paged_el
    cases same
    refine ⟨t, ?_, h₂⟩
    have tokens : exprTyWith place borrow (placeExpr (.node "place" ks)) = some t := given
    have known : (src.fns.all fun f => (typedExprs f).all fun x =>
        !isPage f x || decide (x.2.tokens.map (·.text) = ["p", "^", ".", "pages", "[", "k", "]"])) = true := by
      decide +kernel
    have k := List.all_eq_true.mp (List.all_eq_true.mp known f hf) _ hx
    have is : isPage f (pos, placeExpr (.node "place" ks)) = true := hp
    rw [is] at k
    have texts : (placeExpr (.node "place" ks)).tokens.map (·.text) = ["p", "^", ".", "pages", "[", "k", "]"] := by
      simpa using k
    unfold exprTyWith at tokens
    rw [texts] at tokens
    exact tokens
  · exact absurd hp (by simp)

/-- A reading that gives a page's place no type is refused. -/
theorem untyped_refused : ¬ TypesRead src prm (readingWith (fun _ _ => none) none (some pageRef)) := by
  intro types
  obtain ⟨t, h, _⟩ := page_typed types
  exact absurd h (by simp)

/-- So is one that gives it a type of other elements: `u64` has none. -/
theorem elements_refused : ¬ TypesRead src prm (readingWith (fun _ _ => none) (some word) (some pageRef)) := by
  intro types
  obtain ⟨t, h, el⟩ := page_typed types
  cases h
  exact absurd el (by decide +kernel)

/-! ## A field that is named `pages` -/

/-- A type that is not paged with a field `pages` at the index 1. -/
def book : MT := .owned (Ty.prelude "Book")

abbrev bookSetting : StateSetting := settingWith fun t f => if t = book ∧ f = "pages" then some (1, word) else none

/-- The rows' parameters with one position for every field. -/
def placing (i : Nat) : RowParams := { prm with step := fun _ _ => some i }

private theorem book_plain : pageStep bookSetting book pages = false :=
  pageStep_unpaged (by decide +kernel) pages

/-- The field's own index is accepted. -/
theorem field_read : StepsSelect (placing 1) src bookSetting book [pages] := by
  rw [stepsSelect_cons book_plain]
  refine ⟨?_, fun h => absurd h (by decide +kernel), fun _ h => absurd rfl h⟩
  show ∀ i, some 1 = some i → (bookSetting.field book "pages").map (·.1) = some i
  intro i hi
  cases hi
  decide +kernel

/-- Another is not. -/
theorem field_misplaced : ¬ StepsSelect (placing 0) src bookSetting book [pages] := by
  intro h
  rw [stepsSelect_cons book_plain] at h
  have step : ∀ i, some 0 = some i → (bookSetting.field book "pages").map (·.1) = some i := h.1
  have e := step 0 rfl
  revert e
  decide +kernel

#print axioms selector_read

end PageSelectors
