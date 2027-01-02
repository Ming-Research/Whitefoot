import Fixtures.Calls
import Whitefoot.StateRows

/-!
# EFF-1's judgment of small rows, compared with its sentences read on text

`Fixtures/Calls.lean` gives single rows with the answer each has. Here every
row of one entry and of two over the paths of a type, and every row of three in
canonical order, is judged twice: by `eff1Check` over part L3's types, and by a
reading of EFF-1's conditions 1 to 9 (`spec/kernel-spec.md`) that sees a
path as the words that write it and takes from a table which paths a type
supplies and which places are windows [WIN-1, MSR-1, REF-4]. So a row refused
though the specification accepts it is found, as one accepted though the specification refuses
it, and the entry, the condition and what the condition names are compared.

The second part compares `writtenAs` with the equality of paths, for each path
of one selection that a region has.
-/

namespace RowLengthsTesting

open Kernel Probe.Calls

/-- A path, by the words that write it. -/
abbrev Words := List String

/-- A type a row's parameter `w` has: the places of it that are windows, paths
it supplies, and paths of which it supplies all but the last word. The names in
`fields` are fields. -/
structure Shape where
  name : String
  ty : Kernel.Ty
  windows : List Words
  supplied : List Words
  unsupplied : List Words
  fields : List String := []

def slots (t : Kernel.Ty) : Kernel.Ty := .named (.prelude "Slots") [t] [.lit 4] []
def box (t : Kernel.Ty) : Kernel.Ty := .named (.prelude "Box") [t] [] []

def shapes : List Shape := [
  { name := "Slots<Slots<u8, 4>, 4>", ty := slotsOfSlots, windows := [[], ["[k]"], ["last"], ["next"]],
    supplied := [[], ["len"], ["cap"], ["filled"], ["free"], ["last"], ["next"], ["[k]"], ["last", "len"], ["last", "cap"],
      ["last", "last"], ["[k]", "len"], ["[k]", "filled"], ["next", "next"]],
    unsupplied := [["head"]] },
  { name := "Paged<u8>", ty := pagedU8, windows := [[]],
    supplied := [[], ["len"], ["cap"], ["pages.len"], ["pages[k]"], ["pages[k]", "len"], ["pages[k]", "[k]"], ["last"],
      ["next"], ["[k]"], ["[j..k]"], ["[j..k]", "len"], ["[x]"], ["[x..k]", "len"], ["pages[x]"]],
    unsupplied := [["head"], ["pages[k]", "cap"], ["last", "len"]] },
  { name := "Ring<u8, 4>", ty := ringU8x4, windows := [[]],
    supplied := [[], ["len"], ["cap"], ["head"], ["last"], ["free"], ["[k]"]],
    unsupplied := [["pages.len"], ["pages[k]"]] },
  { name := "Array<u8, 4>", ty := arrayU8x4, windows := [], supplied := [[], ["len"], ["[k]"], ["[x]"], ["[k..x]"]],
    unsupplied := [["cap"], ["last"]] },
  { name := "Segments<u8>", ty := segmentsU8, windows := [], supplied := [[], ["len"]],
    unsupplied := [["cap"], ["next"]] },
  { name := "KeySet", ty := .named (.prelude "KeySet") [] [] [], windows := [], supplied := [[], ["len"], ["bytes"]],
    unsupplied := [["cap"]] },
  { name := "Box<Slots<Slots<u8, 4>, 4>>", ty := box (slots slotsU8x4), fields := ["inner"],
    windows := [["inner"], ["inner", "[k]"], ["inner", "last"]],
    supplied := [[], ["inner"], ["inner", "len"], ["inner", "cap"], ["inner", "filled"], ["inner", "last", "last"],
      ["inner", "last", "len"], ["inner", "[k]", "next"], ["inner", "[k]", "len"]],
    unsupplied := [["len"]] },
  { name := "Box<Segments<u8>>", ty := box segmentsU8, fields := ["inner"], windows := [],
    supplied := [[], ["inner"], ["inner", "len"]], unsupplied := [["inner", "cap"]] }]

/-! ## The specification's conditions on words -/

abbrev Row := List (Cat × Words)

/-- The entry a condition refuses, the condition's number, and the step or the
covering entry it names, 0 where it names none. -/
abbrev Answer := Option (Nat × Nat × Nat)

def spelled (p : Words) : String := p.foldl (fun s t => s ++ (if t.startsWith "[" then "" else ".") ++ t) "w"

/-- The path of the descriptor word: the page count's is the length's [OP-15]. -/
def word (p : Words) : Words := p.map fun t => if t == "pages.len" then "len" else t

/-- Whether another entry covers this one. -/
def covers (o e : Cat × Words) : Bool :=
  (word o.2).isPrefixOf (word e.2) &&
    ((o.1 == .writes && e.1 == .reads) || (o.1 == e.1 && (word o.2).length < (word e.2).length))

/-- Conditions 1 and 3 to 7 of the entry `e` after the entries `before`, each
entry having a reference parameter as its root. Conditions 1 and 5 are one
answer of the model, as they have one site. -/
def formed (s : Shape) (before : Row) (e : Cat × Words) : Option (Nat × Nat) :=
  let same := before.filter (·.1 == e.1)
  if e.1 == .reads && before.any (·.1 == .writes) then some (1, 0)
  else if s.unsupplied.contains e.2 then some (3, e.2.length - 1)
  else if e.2.any (["[x]", "[k..x]", "[x..k]", "pages[x]"].contains ·) then some (4, 0)
  else if same.any fun o => decide (spelled e.2 < spelled o.2) then some (1, 0)
  else if e.1 == .writes && (e.2.getLast?.any (["len", "cap", "head", "bytes", "pages.len"].contains ·)) &&
      !(e.2.getLast? == some "len" && s.windows.contains e.2.dropLast) then some (6, 0)
  else if same.any fun o => word o.2 == word e.2 then some (7, 0)
  else none

/-- The first step at which a path names a part or a page of a window whose
length the row does not name. -/
def lengthOwed (row : Row) (p : Words) : Option Nat :=
  (List.range p.length).find? fun k =>
    (["filled", "last", "next", "free", "pages[k]", "pages[x]"].contains (p.getD k "")) &&
      !row.any fun o => word o.2 == p.take k ++ ["len"] || o.2.isPrefixOf (p.take k)

def specified (s : Shape) (row : Row) : Answer :=
  let at_ := row.zipIdx
  (at_.findSome? fun (e, i) => (formed s (row.take i) e).map (i, ·)).or
    ((at_.findSome? fun (e, i) => (at_.find? fun (o, j) => i != j && covers o e).map fun (_, j) => (i, 8, j)).or
      (at_.findSome? fun (e, i) => (lengthOwed row e.2).map fun k => (i, 9, k)))

/-! ## The model's answer -/

def stepOf (fields : List String) (t : String) : RStep :=
  if fields.contains t then .field t
  else
    match t with
    | "filled" => .part .filled
    | "last" => .part .last
    | "next" => .part .next
    | "free" => .part .free
    | "pages[k]" => .page "k"
    | "pages[x]" => .page "x"
    | "[k]" => .index "k"
    | "[j..k]" => .range "j" "k"
    | "[x]" => .index "x"
    | "[k..x]" => .range "k" "x"
    | "[x..k]" => .range "x" "k"
    | "pages.len" => .measure "len"
    | m => .measure m

def entryOf (s : Shape) (e : Cat × Words) : Entry :=
  { cat := e.1, root := "w", steps := e.2.map (stepOf s.fields), pageCount := e.2.getLast? == some "pages.len" }

def model (s : Shape) (row : Row) : Answer :=
  (eff1Check [l3Param "w" s.ty, l3Param "j" Ty.u64 .owned, l3Param "k" Ty.u64 .owned, l3Param "x" (.int 64 true) .owned]
      (row.map (entryOf s))).map fun f =>
    (f.entry, match f.why with
      | .notCanonical => (1, 0)
      | .rootNotReference => (2, 0)
      | .stepNotSupplied k => (3, k)
      | .positionNotU64 _ => (4, 0)
      | .measureNotWritable => (6, 0)
      | .repeated => (7, 0)
      | .covered j => (8, j)
      | .lengthMissing k => (9, k))

/-! ## The rows compared -/

/-- Every entry over a type's paths, in the canonical order. -/
def entries (s : Shape) : List (Cat × Words) :=
  let paths := ((s.supplied ++ s.unsupplied).toArray.qsort fun a b => decide (spelled a < spelled b)).toList
  paths.map (Cat.reads, ·) ++ paths.map (Cat.writes, ·)

/-- The lists of `n` elements of a list, in its order. -/
def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, x :: xs => (choose n xs).map (x :: ·) ++ choose (n + 1) xs

def rows (s : Shape) : List Row :=
  let es := entries s
  es.map ([·]) ++ (es.flatMap fun a => es.map fun b => [a, b]) ++ choose 3 (es.filter fun e => !s.unsupplied.contains e.2)

def written (row : Row) : String :=
  ", ".intercalate (row.map fun (c, p) => (if c == .reads then "reads(" else "writes(") ++ spelled p ++ ")")

/-- The rows of a type the two judge differently. -/
def differing (s : Shape) : List String :=
  (rows s).filterMap fun row =>
    if model s row == specified s row then none
    else some s!"{written row} over {s.name}: {model s row}, by the specification {specified s row}"

def report (bad : List String) : IO Unit :=
  unless bad.isEmpty do throw (IO.userError (s!"{bad.length} differ:\n" ++ "\n".intercalate (bad.take 40)))

#eval report (shapes.flatMap differing)

-- The rows reach every condition compared, and rows accepted with a part, a
-- page and a written length.
#guard [1, 3, 4, 6, 7, 8, 9].all fun c => shapes.any fun s => (rows s).any fun r => (specified s r).any (·.2.1 == c)
#guard ["last", "pages[k]", "len"].all fun t => shapes.any fun s => (rows s).any fun r =>
  specified s r == none && r.any fun e => e.1 == .writes && e.2.contains t

-- A field that only shares a spelling with a part or a measure is a field.
#guard eff1Check [refP "w"] [ent .writes "w" [.field "cap"], ent .writes "w" [.field "next"]] == none

/-! ## A region and the path that writes it -/

/-- Paths of at most one selection, each with the region that selects what it
names. A segment is written as an element is. -/
def regions : List (RowRegion × List RStep) :=
  let before : List (SPath × List RStep) := [([], []), ([.field "a"], [.field "a"]), ([.index "i"], [.index "i"])]
  let selected : List (SRowSelection × List RStep) := [(.whole, []), (.window "next", [.part .next]),
    (.window "last", [.part .last]), (.window "filled", [.part .filled]), (.window "free", [.part .free]),
    (.page "i", [.page "i"]), (.page "j", [.page "j"]), (.segment "i", [.index "i"]), (.interval "i" "j", [.range "i" "j"]),
    (.interval "j" "i", [.range "j" "i"]), (.measure "len", [.measure "len"]), (.measure "last", [.measure "last"])]
  let after : List (SPath × List RStep) := [([], []), ([.field "last"], [.field "last"]),
    ([.payload "Some" "value"], [.payload "Some" "value"])]
  before.flatMap fun (b, b') => selected.flatMap fun (s, s') => after.map fun (a, a') =>
    ({ path := b, selection := s, suffix := a }, b' ++ s' ++ a')

-- A region is written as its own path and as no other.
#guard regions.all fun (r, p) => regions.all fun (_, q) => writtenAs r q == (p == q)

end RowLengthsTesting
