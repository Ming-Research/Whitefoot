import Fixtures.ReadBodyRows
import Fixtures.ProgramCalls
import Fixtures.ProgramRows

/-!
# The lengths of segments, pages and ranges, and the count of pages, as operands

Each length that names a run's elements directly is read from a source text
and run: `s[i].len`, `p.pages[k].len`, `p[lo..hi].len` and `p.pages.len`.
Every step is compared with the node read for its point, at the accesses it
makes and the values it writes, passes or returns.
-/

namespace Kernel.RunLengthOperands

open ReadProgram ReadProgram.Fixtures
open OwnFixture (expectEq expectNone)

local instance : DecidableEq Ty := Ty.decEq

/-! ## Each step against its node -/

/-- An array of its own whose element `n` is `10 + n`. -/
def words : Owned := .fullArray ((List.range 8).map fun n => u64V (10 + n))

/-- `main` over a box of `kind` storage, `run` naming the storage and `xs` an
array of its own. -/
def over (kind helpers body : String) : SourceProgram := bundle
  (helpers ++ "fn main(b: Box<" ++ kind ++ "<u64>>, xs: Array<u64, 8>, i: u64) -> result: u64 pure {\n  let run = &b.inner;\n  " ++
    body ++ "\n}\n")

/-- What the ownership bodies of a program are read from, with the rows'
parameters of the same program. -/
def inputsOf (src : SourceProgram) : Option (ReadBodies.Inputs Ty) :=
  let b := builtOf given src
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  bodyInputs b o prm (chapterInput b o prm)

/-- Three segments of 2, 0 and 4 elements. -/
def segments : Owned := rebox (L3.segmentsMake [2, 0, 4] (u64V 7))

/-- Two elements in one page. -/
def pages : Owned := rebox (.arrayParts 2 (Parts.ofList [some (u64V 8), some (u64V 9)]))

/-- What a run of `main` gives: where a step differs from its node by the
checks of `rowDifferences`, whether every step realizes its node after
`change` altered what the step did and `stores` the stores that the statement
after the first left behind each access, and the number returned. -/
def compare (src : SourceProgram) (held : Owned) (n : Nat)
    (change : RowResult SourcePt → RowResult SourcePt := id) (stores : Store → Store := id) : List String × Bool × Option Int := Id.run do
  let some inp := inputsOf src | return (["no inputs"], false, none)
  let r ← match ReadBodies.readBodies inp with
    | .ok r => r
    | .error us => return ([ReadBodies.Fixtures.showUnread us], false, none)
  let prm := r.params inp.tc inp.prm
  let code : SourceCodeK := { source := inp.src, params := prm }
  let start : Machine SourcePt := Machine.startAt (Code.entry code) (Code.consts code)
    { args := [("b", .owned held), ("xs", .owned words), ("i", .owned (u64V n))] }
  let ms := FirstCaseProbe.picked code {} 600 start
  let mut values : List ((ActId × Sym) × Nat) := []
  let mut bad : List String := []
  let mut same := true
  for m in ms do
    if m.ended.isSome then continue
    for st in m.strands do
      let (.run, [], f :: rest) := (st.mode, st.pending, st.frames) | continue
      values := ReadBodies.Fixtures.captured inp r prm m st f ++ values
      let now := values
      let value : Frame SourcePt → Valuation := fun f s => (now.lookup (f.act, s)).getD 0
      let nodes : OwnFixture.RowNodes Ty := {
        cells := inp.tc, prog := r.prog, nodeOf := { node := r.bodyNode }, answers := ReadBodies.Fixtures.inRange
        values := fun _ => value, plain := .int 64 false }
      bad := bad ++ (OwnFixture.rowDifferences nodes code m st).map fun (p, why) => s!"{p}: {why}"
      let some (fn, j) := r.bodyNode f.point | return (["no node"], false, none)
      let res := change (execRow st.reach (Code.rowAt code f.point f.act) m.store [])
      let before := fun k => (rowStoreBefore code m st f k).map (if f.point.pos == [1] then stores else id)
      same := same && stepRealizes inp.tc (value f) r.prog nodes.nodeOf nodes.answers fn j m.store f.act
        before (f :: rest) res
  let result := match ms.getLast?.bind (·.ended) with
    | some [.owned (.int _ _ v)] => some v
    | _ => none
  return (bad.eraseDups, same, result)

/-- The storage a length is of, its spelling, the box at the start, `i` and
the length. -/
def lengths : List (String × String × Owned × Nat × Int) := [
  ("Segments", "run^[i].len", segments, 0, 2),
  ("Segments", "run^[i].len", segments, 1, 0),
  ("Segments", "run^[i].len", segments, 2, 4),
  ("Segments", "b.inner[i].len", segments, 2, 4),
  ("Paged", "run^.pages[i].len", pages, 0, 2),
  ("Paged", "b.inner.pages[i].len", pages, 0, 2),
  ("Paged", "run^[i..2_u64].len", pages, 1, 1),
  ("Paged", "run^[i..2_u64].len", pages, 2, 0),
  ("Paged", "run^.pages.len", pages, 0, 1),
  ("Paged", "b.inner.pages.len", pages, 0, 1)]

/-- The programs that use a length, each with what it returns: the length
returned, bound, passed, compared, as an offset and as the end of a range. -/
def uses (len : String) : List (String × String × String × (Int → Int)) := [
  ("returned", "", "return " ++ len ++ ";", id),
  ("bound", "", "let n = " ++ len ++ ";\n  return n;", id),
  ("passed", "fn same(x: u64) -> result: u64 pure {\n  return x;\n}\n\n", "return same(x: " ++ len ++ ");", id),
  ("compared", "", "if " ++ len ++ " == 0_u64 {\n    return 1_u64;\n  }\n  return 0_u64;", fun n => if n == 0 then 1 else 0),
  ("an offset", "", "return xs[" ++ len ++ "];", fun n => 10 + n),
  ("an endpoint", "", "let part = &xs[0_u64.." ++ len ++ "];\n  return part^.len;", id)]

#eval expectNone "steps that differ from their nodes" <| lengths.flatMap fun (kind, len, held, i, want) =>
  (uses len).filterMap fun (what, helpers, body, gives) =>
    let got := compare (over kind helpers body) held i
    if got == ([], true, some (gives want)) then none else some s!"{what}, {len} at {i}: {got}\n"

/-- A step whose accesses are those `change` gives of its own. -/
def accessing (change : List RowEvent → List RowEvent) : RowResult SourcePt → RowResult SourcePt
  | .ok s evs c => .ok s (change evs) c
  | r => r

/-- A store in which `n` holds one more. -/
def oneMore (st : Store) : Store :=
  { st with roots := st.roots.map fun (r, h) => match r, h with
      | .binding _ "n", .owned (.int w g n) => (r, .owned (.int w g (n + 1)))
      | _, _ => (r, h) }

/-- Whether the only `return` of a length realizes its node after `change`. -/
def returned (kind len : String) (held : Owned) (i : Nat) (change : RowResult SourcePt → RowResult SourcePt) : Bool :=
  (compare (over kind "" ("return " ++ len ++ ";")) held i change).2.1

/-- A read under the storage that `main` owns. -/
def readUnder (steps : List Nat) : RowEvent → Bool
  | .access a _ => a.kind == .read && a.place.path.drop (a.place.path.length - steps.length) == steps
  | _ => false

#eval lengths.map fun (kind, len, held, i, _) =>
  let bound := over kind "" ("let n = " ++ len ++ ";\n  return n;")
  (len, compare bound held i, compare bound held i id oneMore)
-- One more than the count is refused of the binding that keeps each length.
#guard lengths.all fun (kind, len, held, i, _) =>
  let bound := over kind "" ("let n = " ++ len ++ ";\n  return n;")
  (compare bound held i).2.1 && !(compare bound held i id oneMore).2.1
-- A read made twice is refused, which the length's own path would add.
#guard lengths.all fun (kind, len, held, i, _) =>
  !returned kind len held i (accessing fun evs => match evs.getLast? with
    | some e => evs ++ [e]
    | none => [.access { kind := .read, place := .binding ([], 0) "b" } none])
-- A segment's length reads the boundaries and a page's the length word.
#guard !returned "Segments" "run^[i].len" segments 0 (accessing (·.filter (!readUnder [Layout.bounds] ·)))
#guard !returned "Paged" "run^.pages[i].len" pages 0 (accessing (·.filter (!readUnder [Layout.len] ·)))
#guard !returned "Paged" "run^.pages.len" pages 0 (accessing (·.filter (!readUnder [Layout.len] ·)))

/-! ## The numbers read -/

/-- `main` returning a number. -/
def number (body : String) : SourceProgram := bundle ("fn main() -> result: u64 pure {\n  " ++ body ++ "\n}\n")

/-- Segments of 2, 0 and 4 elements. -/
def threeSegments (last : String) : SourceProgram := number
  ("let ns = array_filled::<u64, 3>(value: 2_u64);\n  set ns[1_u64] = 0_u64;\n  set ns[2_u64] = 4_u64;\n  " ++
    "let s = box_segments_filled::<u64>(lengths: &ns[0_u64..3_u64], value: 7_u64);\n  " ++ last)

/-- Five elements of 1024 bytes, whose pages hold four. -/
def fivePaged (last : String) : SourceProgram := number
  ("let big = array_filled::<u64, 128>(value: 7_u64);\n  let p = box_paged_new::<Array<u64, 128>>(capacity: 5_u64);\n  " ++
    String.join (List.replicate 5 "place_back(window: &p.inner, value: big);\n  ") ++ last)

#guard (L3.actualCells (Inventory.of []) L3.segmentsLengths).pageSize
  (Ty.prelude "Paged" [Ty.prelude "Array" [Ty.u64] [.lit 128]]) == 4

#eval expectEq "the lengths of three segments"
  (["0", "1", "2"].map fun k => runs (threeSegments ("return s.inner[" ++ k ++ "_u64].len;"))) ["2", "0", "4"]
#eval expectEq "five elements in pages of four: two pages' lengths, their count and the window's length"
  (["pages[0_u64].len", "pages[1_u64].len", "pages.len", "len"].map fun l => runs (fivePaged ("return p.inner." ++ l ++ ";")))
  ["4", "1", "2", "5"]
#eval expectEq "an empty storage has no page"
  (runs (number "let p = box_paged_new::<u64>(capacity: 5_u64);\n  return p.inner.pages.len;")) "0"

/-- A page borrowed at length 1 and an append after it. -/
def appended (last : String) : SourceProgram := number
  ("let p = box_paged_new::<u64>(capacity: 3_u64);\n  place_back(window: &p.inner, value: 7_u64);\n  " ++
    "let page = &p.inner.pages[0_u64];\n  place_back(window: &p.inner, value: 11_u64);\n  " ++ last)

#eval expectEq "a borrowed page's length after an append, and the page's own"
  [runs (appended "return page^.len;"), runs (appended "return p.inner.pages[0_u64].len;")] ["1", "2"]

/-! ## Bounds [REF-4, OP-4] -/

/-- What each refusal of a program's states leaves underived: the order of two
endpoints, or an offset or endpoint against a measure. -/
def underived (src : SourceProgram) : Option (List String) := do
  let b := builtOf given src
  let o := outerOf b
  let ps ← readPoints b o []
  let prm := ps.code.base.params
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  return ((stateRejections sp b.source (srcCode prm sp b.source) ObligationProblem.derives).map fun r =>
    match r.fault with
    | .obligation (.entails _ (.rel (.cmp _ _ (.measure _ m)))) => "below " ++ m
    | .obligation (.entails _ (.rel (.cmp ..))) => "order"
    | _ => "other").eraseDups

/-- One function over `kind` storage of which `known` holds. -/
def bounded (kind known len : String) : SourceProgram := bundle
  ("fn size(s: &" ++ kind ++ "<u64>) -> result: u64 reads(s) contract {\n  requires " ++ known ++ ";\n} {\n  return " ++
    len ++ ";\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

#eval expectEq "indexes at and below the count" ([
    bounded "Segments" "s^.len == 3_u64" "s^[3_u64].len", bounded "Segments" "s^.len == 3_u64" "s^[2_u64].len",
    bounded "Paged" "s^.pages.len == 2_u64" "s^.pages[2_u64].len",
    bounded "Paged" "s^.pages.len == 2_u64" "s^.pages[1_u64].len"].map underived)
  [some ["below len"], some [], some ["below pages.len"], some []]
#eval expectEq "a range of two elements out of order, past its base, and within it" ([
    "s^[2_u64..1_u64].len", "s^[1_u64..3_u64].len", "s^[1_u64..2_u64].len", "s^[2_u64..2_u64].len"].map fun len =>
      underived (bounded "Paged" "s^.len == 2_u64" len))
  [some ["order"], some ["below len"], some [], some []]
#eval expectEq "the lengths of the ranges within it"
  (["1", "2"].map fun lo => runs (appended ("return p.inner[" ++ lo ++ "_u64..2_u64].len;"))) ["1", "0"]

/-! ## Rows [EFF-1, EFF-2] -/

/-- A function over `kind` storage whose row is `row` and which returns `len`. -/
def declaring (kind row known len : String) : SourceProgram := bundle
  ("fn size(s: &" ++ kind ++ "<u64>, i: u64, j: u64) -> result: u64 " ++ row ++ " contract {\n  requires " ++ known ++
    ";\n} {\n  return " ++ len ++ ";\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

/-- The four lengths, with the row that states exactly what each reads. -/
def declared : List (String × String × String × String) := [
  ("Segments", "i < s^.len", "s^[i].len", "reads(s[i].len)"),
  ("Paged", "i < s^.pages.len", "s^.pages[i].len", "reads(s.len), reads(s.pages[i].len)"),
  ("Paged", "i <= j;\n  requires j <= s^.len", "s^[i..j].len", "reads(s[i..j].len)"),
  ("Paged", "i <= j", "s^.pages.len", "reads(s.pages.len)")]

#eval expectNone "rows" <| declared.flatMap fun (kind, known, len, exact) =>
  [("pure", some ["EFF-2"]), (exact, some []), ("reads(s)", some [])].filterMap fun (row, want) =>
    let got := callVerdicts (declaring kind row known len)
    if got == want then none else some s!"{row} over {len}: {got}\n"
#eval (do
  let b := builtOf given (declaring "Paged" "reads(s.len), reads(s.pages[i].len)" "i < s^.pages.len" "s^.pages[i].len")
  let data ← readCalls b (outerOf b) []
  letI := b.typeSys
  return data.functions.filterMap fun f => f.body.bind fun body =>
    (eff2Check data.functions f.boundary body).map reprStr : Option (List String))
#eval expectEq "the count of segments in place of a segment's length, the length of the window in place of a page's, and a page's without it"
  [callVerdicts (declaring "Segments" "reads(s.len)" "i < s^.len" "s^[i].len"),
    callVerdicts (declaring "Paged" "reads(s.len)" "i < s^.pages.len" "s^.pages[i].len"),
    callVerdicts (declaring "Paged" "reads(s.pages[i].len)" "i < s^.pages.len" "s^.pages[i].len")]
  [some ["EFF-2"], some ["EFF-2"], some ["EFF-1"]]

end Kernel.RunLengthOperands
