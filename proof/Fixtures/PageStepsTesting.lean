import Fixtures.PageSelectors

/-!
# The steps below a selected page (#1973)

`PageSelectors.lean` holds a page borrowed whole, a page count and a page's
length. Here the place goes on: to an element of the page, a field of that
element, a page of a paged field of it, and a run of the page's elements.

The reference is the specification. `pages` selects pages only after a place whose type
keeps its elements in pages, and is a field's name after any other [TYPE-10,
TYPE-12]; a page is a contiguous run of the container's elements, which
supplies no capacity, head or pages [REF-4, EFF-1], and its subscripts and
ranges select within it. So `p.pages[k][j].pages`, of an element that declares
a field `pages`, names the selector and then a field.
-/

namespace PageStepsTesting

open Kernel PageSelectors

/-! ## The types -/

def itemTy : Ty := Ty.prelude "Item"

/-- A struct with the fields `deep: Paged<u64>`, `pages: u64` and `mark: u64`. -/
def item : MT := .owned itemTy

/-- `Paged<Item>`, a reference to it, and a page of it. -/
def shelf : MT := .owned (Ty.prelude "Paged" [itemTy])
def shelfRef : MT := .ref (.one (Ty.prelude "Paged" [itemTy]))
def leaf : MT := .owned (Ty.prelude "Run" [itemTy])

def itemField (t : MT) (f : String) : Option (Nat × MT) :=
  if t = item then
    if f == "deep" then some (0, paged) else if f == "pages" then some (1, word) else if f == "mark" then some (2, word) else none
  else none

def shelfCells : TypeCells MT :=
  { cells with
    elem := fun t => if t = shelf ∨ t = leaf then some item else cells.elem t
    window := fun t => decide (t = shelf) || cells.window t
    pageSize := fun t => if t = shelf then 4 else cells.pageSize t }

def shelfRel : RelSetting :=
  { relWith itemField with
    element := shelfCells.elem
    referent := fun (t : MT) => if t = shelfRef then some shelf else (relWith itemField).referent t
    hasMeasure := fun (t : MT) m => (decide (t = shelf) || decide (t = paged)) && ["len", "cap", "head", "pages.len"].contains m }

abbrev shelves : StateSetting :=
  { settingWith itemField with
    toRelSetting := shelfRel
    rangeCells := some shelfCells }

instance : DecidableEq shelves.Ty := inferInstanceAs (DecidableEq MT)

def shelfPageTy (t : MT) : Option MT := if t = shelf then some leaf else pageTy t

theorem shelfPageTypes : PageTypes (σ := shelves) shelfPageTy := by
  intro (t : MT) (u : MT) h
  unfold shelfPageTy at h
  by_cases ht : t = shelf
  · rw [ite_eq_left ht] at h
    cases h
    subst ht
    exact ⟨item, by decide +kernel, by decide +kernel⟩
  · rw [ite_eq_right ht] at h
    unfold pageTy at h
    by_cases hp : t = paged
    · rw [ite_eq_left hp] at h
      cases h
      subst hp
      exact ⟨word, by decide +kernel, by decide +kernel⟩
    · rw [ite_eq_right hp] at h
      exact absurd h (by simp)

/-! ## The type a path reaches -/

def reach (path : SPath) : Option MT := reachedPath (σ := shelves) shelfPageTy shelf path

private def sel : SStep := .field "pages"
private def ix : SStep := .index "*"

#guard reach [sel, ix] == some leaf
#guard reach [sel, ix, ix] == some item
#guard reach [sel, ix, ix, .field "mark"] == some word
-- The second `pages` follows an element, which is not paged: it is the field.
#guard reach [sel, ix, ix, .field "pages"] == some word
#guard reach [sel, ix, ix, .field "deep"] == some paged
#guard reach [sel, ix, ix, .field "deep", sel, ix] == some page
#guard reach [sel, ix, ix, .field "deep", sel, ix, ix] == some word
#guard reach [sel, ix, ix, .field "deep", sel, .field "len"] == some word

-- The selector alone, a measure other than its length, a step after its
-- length, and a page's own capacity or pages are places of no type.
#guard [[sel], [sel, .field "cap"], [sel, .field "head"], [sel, .field "len", .field "len"], [sel, .payload "Made" "len"],
  [sel, ix, .field "cap"], [sel, ix, sel], [sel, ix, sel, ix], [sel, ix, sel, .field "len"],
  [sel, ix, ix, sel, ix]].all fun path => reach path == none

/-! ## The types of a function's places -/

/-- A function whose places go on below a page. -/
def deepSrc : Source := readSource (.node "program" (judgedItems (linesBytes [
  "fn more(p: &Paged<Item>, k: u64, j: u64) -> result: u64 reads(p) {",
  "  let a = p^.pages[k][j].pages;",
  "  let b = &p^.pages[k][j].deep.pages[j];",
  "  let c = p^.pages[k][j].deep.pages.len;",
  "  return a;",
  "}"])))

def deepRoot (b : String) : Option MT :=
  if b == "p" then some shelfRef
  else if ["k", "j", binderName "a" [0], binderName "c" [2]].contains b then some word
  else if b == binderName "b" [1] then some pageRef
  else none

/-- The reading, `field` being the type it gives `p^.pages[k][j].pages` and
`below` that of the page of the element's own paged field. -/
def deepReading (field below : Option MT) : SourceStateParams shelves where
  entry := fun f =>
    if f.name == "more" then
      some { fn := "more", params := [("p", shelfRef, true), ("k", word, false), ("j", word, false)],
             contract := { params := ["p", "k", "j"], result := "result", requires := [], ensures := [] }, ctx := {} }
    else none
  declared := fun _ => none
  litTy := fun _ => none
  exprTy := fun _ _ e =>
    match String.join (e.tokens.map (·.text)) with
    | "k" | "j" | "a" => some word
    | "p^.pages[k][j].pages" => field
    | "p^.pages[k][j]" => some item
    | "&p^.pages[k][j]" => some (.ref (.one itemTy))
    | "p^.pages[k][j].deep.pages[j]" => below
    | "&p^.pages[k][j].deep.pages[j]" => some pageRef
    | "p^.pages[k][j].deep.pages.len" => some word
    | _ => none
  refOf := fun _ => none
  stateOf := fun _ => none
  headerInvariants := fun _ _ => []
  localInvariant := fun _ _ => none
  separation := fun _ _ => none
  rowReading := fun _ _ _ => none

/-- Whether the reading's types are those the source fixes. -/
def deepTyped (field below : Option MT) : Bool :=
  deepSrc.fns.map (·.name) == ["more"] &&
    deepSrc.fns.all fun f => givesB (typeEquations prm (deepReading field below) deepSrc f deepRoot shelfPageTy)

#guard deepTyped (some word) (some page)
#guard !deepTyped (some paged) (some page)
#guard !deepTyped none (some page)
#guard !deepTyped (some word) (some leaf)
#guard !deepTyped (some word) none

/-! ## The rows beside the setting

Each step below begins at a byte of its own, as in a source, so the rows may
answer one name `pages` at one place and not at the other. -/

private def tok (n : Nat) (s : String) : Tree := .leaf { shape := .lower, text := s, start := n, stop := n + s.length }
private def dot (n : Nat) (f : String) : Tree := .node "psuffix" [tok n ".", tok (n + 1) f]
private def at_ (n : Nat) : Tree := .node "psuffix" [tok n "[", .node "atom" [tok (n + 1) "k"], tok (n + 2) "]"]
private def range (n : Nat) : Tree :=
  .node "psuffix" [tok n "[", .node "atom" [tok (n + 1) "k"],
    .node "range_tail" [tok (n + 2) "..", .node "atom" [tok (n + 3) "j"]], tok (n + 4) "]"]

/-- The names and the productions of a place's steps. -/
private def shape (steps : List Tree) : List (List (String × String)) :=
  steps.map fun s => s.kids.map fun k => (k.prod, String.join (k.tokens.map (·.text)))

-- These are the forms the grammar derives.
#guard (deepSrc.fns.flatMap typedExprs).any fun x => match x.2 with
  | .node "expr" [.node "atom" [.node "place" (_ :: _ :: steps)]] =>
    shape steps == [[("", "."), ("", "pages")], [("", "["), ("atom", "k"), ("", "]")], [("", "["), ("atom", "j"), ("", "]")],
      [("", "."), ("", "pages")]]
  | _ => false
#guard shape [dot 10 "pages", at_ 20] == [[("", "."), ("", "pages")], [("", "["), ("atom", "k"), ("", "]")]]
private def runSrc : Source := readSource (.node "program" (judgedItems (linesBytes [
  "fn run(p: &Paged<Item>, k: u64, j: u64) -> result: u64 reads(p) {", "  let r = &p^.pages[k][k..j];", "  return k;", "}"])))
#guard match (runSrc.fns.flatMap typedExprs).findSome? fun x => match x.2 with
        | .node "expr" [.node "atom" [.node "borrow_expr" [_, .node "place" ks]]] => some (ks.drop 2)
        | _ => none with
  | some steps => shape steps == shape [dot 10 "pages", at_ 20, range 30]
  | none => false

section Steps

variable {prm : RowParams} {src : Source} {σ : StateSetting} {t : σ.Ty} {rest : List Tree}

private theorem at_selector (h : pagedAt σ t = true) (n : Nat) :
    StepsSelect prm src σ t (dot n "pages" :: rest) =
      (σ.field t "pages" = none ∧ prm.step src (dot n "pages") = none ∧ PagesSelect prm src σ t rest) := by
  have selects : pageStep σ t (dot n "pages") = true := by
    show (("pages" == "pages") && pagedAt σ t) = true
    rw [h]
    rfl
  rw [StepsSelect, ite_eq_left selects]

private theorem at_page (n : Nat) (h : PagesSelect prm src σ t (at_ n :: rest)) :
    (∀ sub, prm.subscript src (at_ n) = some sub → ∃ tc, σ.rangeCells = some tc ∧ tc.subscript t = sub) ∧
      PageSelects prm src σ t rest :=
  (show _ ∧ _ ∧ PageSelects prm src σ t rest from h).2

private theorem page_of (n : Nat) (key : prm.key src (at_ n) = none)
    (cell : ∀ sub, prm.subscript src (at_ n) = some sub → ∃ tc, σ.rangeCells = some tc ∧ tc.subscript t = sub)
    (below : PageSelects prm src σ t rest) : PagesSelect prm src σ t (at_ n :: rest) :=
  show (hasNode (at_ n).kids "range_tail" = false ∧ prm.key src (at_ n) = none) ∧ _ ∧ PageSelects prm src σ t rest from
    ⟨⟨rfl, key⟩, cell, below⟩

private theorem element_of (n : Nat) (cell : prm.subscript src (at_ n) = none ∧ prm.key src (at_ n) = none) {e : σ.Ty} (elem : σ.element t = some e)
    (below : StepsSelect prm src σ e rest) : PageSelects prm src σ t (at_ n :: rest) :=
  show (prm.subscript src (at_ n) = none ∧ prm.key src (at_ n) = none) ∧
      (hasNode (at_ n).kids "range_tail" = true → PageSelects prm src σ t rest) ∧
      (hasNode (at_ n).kids "range_tail" = false → ∃ e, σ.element t = some e ∧ StepsSelect prm src σ e rest) from
    ⟨cell, fun h => absurd (show false = true from h) (by decide), fun _ => ⟨e, elem, below⟩⟩

private theorem at_element (n : Nat) (h : PageSelects prm src σ t (at_ n :: rest)) :
    ∃ e, σ.element t = some e ∧ StepsSelect prm src σ e rest :=
  (show (prm.subscript src (at_ n) = none ∧ prm.key src (at_ n) = none) ∧
      (hasNode (at_ n).kids "range_tail" = true → PageSelects prm src σ t rest) ∧
      (hasNode (at_ n).kids "range_tail" = false → ∃ e, σ.element t = some e ∧ StepsSelect prm src σ e rest) from h).2.2 rfl

private theorem run_of (n : Nat) (cell : prm.subscript src (range n) = none ∧ prm.key src (range n) = none)
    (below : PageSelects prm src σ t rest) :
    PageSelects prm src σ t (range n :: rest) :=
  show (prm.subscript src (range n) = none ∧ prm.key src (range n) = none) ∧
      (hasNode (range n).kids "range_tail" = true → PageSelects prm src σ t rest) ∧
      (hasNode (range n).kids "range_tail" = false → ∃ e, σ.element t = some e ∧ StepsSelect prm src σ e rest) from
    ⟨cell, fun _ => below, fun h => absurd (show true = false from h) (by decide)⟩

/-- A run of the container's elements is no page. -/
theorem range_of_pages_refused (h : pagedAt σ t = true) : ¬ StepsSelect prm src σ t (dot 10 "pages" :: range 20 :: rest) := by
  rw [at_selector h]
  rintro ⟨_, _, run⟩
  have single : (hasNode (range 20).kids "range_tail" = false ∧ _) ∧ _ ∧ PageSelects prm src σ t rest := run
  exact absurd (show true = false from single.1.1) (by decide)

/-- The selector is no place of its own. -/
theorem bare_refused (h : pagedAt σ t = true) : ¬ StepsSelect prm src σ t [dot 10 "pages"] := by
  rw [at_selector h]
  exact fun steps => steps.2.2

/-- A page has no pages and no capacity. -/
theorem page_name_refused (h : pagedAt σ t = true) {f : String} (other : f ≠ "len") :
    ¬ StepsSelect prm src σ t (dot 10 "pages" :: at_ 20 :: dot 30 f :: rest) := by
  rw [at_selector h]
  rintro ⟨_, _, run⟩
  have after : f = "len" ∧ _ := (at_page 20 run).2
  exact other after.1

/-- A run of a page has its own length, not the container's. -/
theorem run_length_refused (h : pagedAt σ t = true) {path : List Nat} (word : prm.measure src (dot 40 "len") = some (.word path)) :
    ¬ StepsSelect prm src σ t [dot 10 "pages", at_ 20, range 30, dot 40 "len"] := by
  rw [at_selector h]
  rintro ⟨_, _, run⟩
  have after : (prm.subscript src (range 30) = none ∧ _) ∧
      (hasNode (range 30).kids "range_tail" = true → PageSelects prm src σ t [dot 40 "len"]) ∧ _ := (at_page 20 run).2
  have own : _ ∧ _ ∧ _ ∧ ∀ how, prm.measure src (dot 40 "len") = some how → how = .elements := after.2.1 rfl
  exact absurd (own.2.2.2 _ word) (by simp)

end Steps

/-- The byte at which a step begins. -/
def firstByte (s : Tree) : Option Nat := s.tokens.head?.map (·.start)

/-- Rows that answer by where a step begins: an ordinary field at the byte 40
by `i`, the container's cell at 20, the element's own paged field's page at 60,
and the length of a run at 50. -/
def rowsAt (i : Nat) : RowParams :=
  { PageSelectors.prm with
    step := fun _ s => if firstByte s == some 40 then some i else none
    subscript := fun _ s => if [some 20, some 60].contains (firstByte s) then some around else none
    measure := fun _ s => if firstByte s == some 50 then some .elements else none }

private theorem shelf_paged : pagedAt shelves shelf = true := by decide +kernel
private theorem paged_paged : pagedAt shelves paged = true := by decide +kernel

private theorem cell_at {t : shelves.Ty} (i n : Nat) (sub : Subscript) (h : (rowsAt i).subscript deepSrc (at_ n) = some sub) :
    ∃ tc, shelves.rangeCells = some tc ∧ tc.subscript t = sub := by
  have h' : (if [some 20, some 60].contains (firstByte (at_ n)) = true then some around else none) = some sub := h
  by_cases c : [some 20, some 60].contains (firstByte (at_ n)) = true
  · rw [ite_eq_left c] at h'
    exact ⟨shelfCells, rfl, Option.some.inj h'⟩
  · rw [ite_eq_right c] at h'
    exact absurd h' (by simp)

private theorem item_plain (f : String) : pageStep shelves item (dot 40 f) = false :=
  pageStep_unpaged (by decide +kernel) _

/-- `p.pages[k][k].pages`: the selector, and the element's field of that name
at its own index. -/
theorem element_field_read : StepsSelect (rowsAt 1) deepSrc shelves shelf [dot 10 "pages", at_ 20, at_ 30, dot 40 "pages"] := by
  rw [at_selector shelf_paged]
  refine ⟨by decide +kernel, rfl, page_of 20 rfl (cell_at 1 20) (element_of 30 ⟨rfl, rfl⟩ (e := item) (show shelfCells.elem shelf = some item by decide +kernel) ?_)⟩
  rw [stepsSelect_cons (item_plain _)]
  refine ⟨?_, fun h => absurd (show false = true from h) (by decide), fun _ h => absurd rfl h⟩
  show ∀ i, some 1 = some i → (shelves.field item "pages").map (·.1) = some i
  intro i hi
  cases hi
  decide +kernel

/-- At another index it is refused. -/
theorem element_field_misplaced :
    ¬ StepsSelect (rowsAt 2) deepSrc shelves shelf [dot 10 "pages", at_ 20, at_ 30, dot 40 "pages"] := by
  rw [at_selector shelf_paged]
  rintro ⟨_, _, run⟩
  obtain ⟨e, he, below⟩ := at_element 30 (at_page 20 run).2
  have he' : some item = some e := (show shelfCells.elem shelf = some item by decide +kernel).symm.trans he
  cases he'
  rw [stepsSelect_cons (item_plain _)] at below
  have step : ∀ i, some 2 = some i → (shelves.field item "pages").map (·.1) = some i := below.1
  exact absurd (step 2 rfl) (by decide +kernel)

/-- `p.pages[k][k].deep.pages[k]`: a page of a paged field of an element. -/
theorem nested_page_read :
    StepsSelect (rowsAt 0) deepSrc shelves shelf [dot 10 "pages", at_ 20, at_ 30, dot 40 "deep", dot 45 "pages", at_ 60] := by
  rw [at_selector shelf_paged]
  refine ⟨by decide +kernel, rfl, page_of 20 rfl (cell_at 0 20) (element_of 30 ⟨rfl, rfl⟩ (e := item) (show shelfCells.elem shelf = some item by decide +kernel) ?_)⟩
  rw [stepsSelect_cons (item_plain _)]
  refine ⟨?_, fun h => absurd (show false = true from h) (by decide), fun _ _ step hs => ?_⟩
  · show ∀ i, some 0 = some i → (shelves.field item "deep").map (·.1) = some i
    intro i hi
    cases hi
    decide +kernel
  · have hs' : some (SStep.field "deep") = some step := hs
    cases hs'
    refine ⟨paged, reachTy_of_path (by decide +kernel), ?_⟩
    rw [at_selector paged_paged]
    exact ⟨by decide +kernel, rfl, page_of 60 rfl (cell_at 0 60) trivial⟩

/-- `p.pages[k][k..j].len`: the length of a run of a page's elements. -/
theorem run_length_read :
    StepsSelect (rowsAt 0) deepSrc shelves shelf [dot 10 "pages", at_ 20, range 30, dot 50 "len"] := by
  rw [at_selector shelf_paged]
  refine ⟨by decide +kernel, rfl, page_of 20 rfl (cell_at 0 20) (run_of 30 ⟨rfl, rfl⟩ ?_)⟩
  show "len" = "len" ∧ ([] : List Tree) = [] ∧ (rowsAt 0).step deepSrc (dot 50 "len") = none ∧
    ∀ how, (rowsAt 0).measure deepSrc (dot 50 "len") = some how → how = .elements
  refine ⟨rfl, rfl, rfl, fun how h => ?_⟩
  have h' : some MeasureRead.elements = some how := h
  exact (Option.some.inj h').symm

end PageStepsTesting
