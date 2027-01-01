import Fixtures.Review2427Third
import Fixtures.ReadingEdges
import Whitefoot.ReadProgram.FormReading

namespace Kernel.Review2427Fourth
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes Review2427 Review2427Again Review2427Third
open ReadProgram.Laws
local instance : DecidableEq Ty := Ty.decEq

def scalar (body : String) := bundle ("fn main() -> result: u8 pure {\n  let xs = array_filled::<u8, 7>(value: 3_u8);\n  set xs[2_u64] = 11_u8;\n  set xs[4_u64] = 19_u8;\n  " ++ body ++ "\n}\n")

def flat := [
  "return xs[2_u64..5_u64][0_u64];",
  "return xs[2_u64..5_u64][2_u64];",
  "let x = &xs[2_u64..5_u64][2_u64];\n  return x^;",
  "let x = &xs[2_u64..5_u64];\n  return x^[2_u64];",
  "let x = &xs;\n  return x^[2_u64..5_u64][2_u64];",
  "return xs[2_u64..5_u64][3_u64];",
  "return xs[2_u64..2_u64][0_u64];",
  "return xs[1_u64..6_u64][1_u64..4_u64][2_u64];",
  "let x = &xs[1_u64..6_u64];\n  return x^[1_u64..4_u64][2_u64];",
  "let x = &xs[1_u64..6_u64];\n  let y = &x^[1_u64..4_u64];\n  return y^[2_u64];",
  "let j = 2_u64;\n  return xs[j..5_u64][j];",
  "let j = 2_u64;\n  return xs[1_u64..5_u64][j];"].map scalar

def matrixOf (expr : String) := bundle ("fn main() -> result: u8 pure {\n  let d = array_filled::<u8, 5>(value: 5_u8);\n  let a = array_filled::<Array<u8, 5>, 6>(value: d);\n  set a[3_u64][2_u64] = 17_u8;\n  return " ++ expr ++ ";\n}\n")
def matrices := ["a[2_u64..5_u64][1_u64][2_u64]","a[3_u64][1_u64..3_u64][1_u64]",
  "a[2_u64..5_u64][1_u64][1_u64..3_u64][1_u64]","a[2_u64..5_u64][1_u64][1_u64..3_u64][2_u64]"].map matrixOf

def field (expr : String) := bundle ("struct Item {\n  a: u16;\n  b: u16;\n}\n\nfn main() -> result: u16 pure {\n  let d = Item(a: 2_u16, b: 23_u16);\n  let a = array_filled::<Item, 5>(value: d);\n  " ++ expr ++ "\n}\n")
def structs := [field "return a[1_u64..3_u64][1_u64].b;",
  field "let r = &a[1_u64..3_u64][1_u64].b;\n  return r^;",
  field "let r = &a[1_u64..3_u64];\n  return r^[1_u64].b;"]
def pages := [paged,DescriptorPrograms.program ".pages[0_u64]" true false,
  DescriptorPrograms.sample "Paged" "&s^.pages[i]",
  bundle "fn main(p: &Paged<u8>) -> result: unit reads(p) {\n  if 1_u64 < p^.len {\n    let x = &p^.pages[0_u64];\n  }\n  return unit;\n}\n",
  bundle "fn main(p: &Paged<u8>) -> result: unit reads(p) {\n  if 1_u64 < p^.len {\n    let x = p^[0_u64..2_u64][1_u64];\n  }\n  return unit;\n}\n"]
def withParam (ty expr : String) := bundle ("fn main(p: &" ++ ty ++ ") -> result: unit reads(p) {\n  if 5_u64 <= p^.len {\n    let z = " ++ expr ++ ";\n  }\n  return unit;\n}\n")
def more := [withParam "[u8]" "p^[2_u64..5_u64][2_u64]",withParam "Run<u32>" "&p^[1_u64..5_u64][1_u64]",
  withParam "Array<Box<u8>, 6>" "p^[1_u64..5_u64][1_u64].inner",
  withParam "Segments<u32>" "&p^[3_u64]",withParam "[u8]" "p^[1_u64..5_u64].len",
  withParam "Array<Array<u8, 3>, 6>" "p^[1_u64..5_u64][1_u64].len"]
-- Compare this revision's traversal with the previous positional one.
def positional (program : SourceProgram) : Option (List Bool) := do
  let r ← (readParallel given program).toOption
  let mut slots := []
  for f in r.built.source.fns do
    let bt ← bodyAt r.built f
    let bindings := bindingTypes r.built.source r.code.base.params r.params f
    for (name,t) in bindings do
      let some u := (show Option MT from t) | none
      match localAnswer bt f name with
      | some v => guard (v == u)
      | none => guard ((bindings.map Prod.fst).count name == 1)
    for (pos,e) in typedExprs f do
      let [.node "atom" [.node "place" ks]] := e.kids | continue
      let q := Tree.node "place" ks
      for (s,i) in (ks.drop 1).zipIdx do
        let .leaf _ :: .node .. :: _ := s.kids | continue
        let (ty,_) ← bt.place pos q i
        let cell ← indexedStep r s
        let expected := stepRead r.input.cells bt ty s
        guard (cell.subscript.isSome == expected.subscript.isSome)
        slots := cell.subscript.isSome :: slots
  return slots

def pageCases := ["p^[1_u64..3_u64][0_u64].inner", "p^[1_u64].inner"].map fun path =>
  bundle ("fn main(p: &Array<Box<Paged<u8>>, 4>) -> result: unit reads(p) {\n  if 0_u64 < " ++ path ++
    ".len {\n    let a = &" ++ path ++ ".pages[0_u64];\n  }\n  return unit;\n}\n")

def pageStepSeen (program : SourceProgram) : Option (List (Bool × Bool × Bool × Bool × Bool)) := do
  let r ← (readParallel given program).toOption
  let mut seen := []
  for f in r.built.source.fns do
    for (pos,e) in typedExprs f do
      let [.node "atom" [.node "place" ks]] := e.kids | continue
      let some (key,held,steps) := placeBase? f pos (.node "place" ks) | continue
      let root := rootFor r.built r.outer r.code.base.params r.input f key
      let mut current ← @startTy r.input.chapterSetting root held
      let mut sliced := false
      for (s,i) in steps.zipIdx do
        let .owned ty := (show MT from current) | none
        let k ← wildStep s
        if pageStep r.input.chapterSetting current s then
          let ix ← steps[i+1]?
          let ss ← indexedStep r s
          let ii ← indexedStep r ix
          seen := ((r.input.field (.owned ty) "pages").isNone,ss.step.isNone,
            !hasNode ix.kids "range_tail",ii.subscript.isSome,
            (reachTy r.input.chapterSetting current k).isNone) :: seen
          break
        if hasNode s.kids "range_tail" then
          sliced := true
        else if i+1 < steps.length then
          if sliced then current ← r.input.element (.owned ty)
          else current ← reachTy r.input.chapterSetting current k
          sliced := false
  return seen

def controls := [generic "unit" "unit" "ixor(x, x)",generic "i32" "7_i32" "ixor(x, x)",
  boundary "127_i8 +checked 7_i8",boundary "9_i16 %checked 0_i16",
  bundle "fn main() -> result: unit pure {\n  return unit;\n  return 2_i8 /checked 1_u32;\n}\n",
  results "x: i8, y: u64, z: i16, m: u32, n: u16" "1_i8, 2_u64, 3_i16, 4_u32, 5_u16",
  results "x: i8, y: u64, z: i16, m: u32, y: u16" "1_i8, 2_u64, 3_i16, 4_u32, 5_u16",
  results "x: i8, y: u64, z: i16, m: u32, y: u64" "1_i8, 2_u64, 3_i16, 4_u32, 5_u64"]

def pagedRead (body : String) := bundle ("fn main() -> result: u64 pure {\n  let a = box_paged_new::<u64>(capacity: 3_u64);\n  place_back(window: &a.inner, value: 9_u64);\n  place_back(window: &a.inner, value: 13_u64);\n  " ++ body ++ "\n}\n")
def onPage := [
  "return a.inner.pages[0_u64][1_u64];",
  "return a.inner.pages[0_u64][0_u64..2_u64][1_u64];",
  "let p = &a.inner.pages[0_u64];\n  return p^[0_u64..2_u64][1_u64];",
  "let p = &a.inner.pages[0_u64];\n  return p^[1_u64..2_u64][0_u64];",
  "let p = &a.inner.pages[0_u64][1_u64..2_u64];\n  return p^[0_u64];",
  "let p = &a.inner.pages[0_u64];\n  return p^.len;",
  "return a.inner[1_u64..2_u64][0_u64];",
  "return a.inner.pages[0_u64].len;"].map pagedRead

-- Check precisely the post-range evidence for an index with no following
-- field, including any number of intervening range steps.
def suffixOK (r : Parallel) (t : Ty) : List Tree → Bool
  | [] => true
  | s :: rest =>
    match s.kids with
    | .leaf _ :: .node .. :: _ =>
      ((indexedStep r s).bind StepRead.subscript).isNone &&
        if hasNode s.kids "range_tail" then suffixOK r t rest
        else rest.isEmpty && (r.input.element (.owned t)).isSome
    | _ => false

theorem suffixOK_sound (r : Parallel) (t : Ty) {ss : List Tree}
    (ok : suffixOK r t ss = true) : SliceRun r t ss := by
  induction ss with
  | nil => exact .done _
  | cons s ss ih =>
    rw [suffixOK] at ok
    split at ok <;> try contradiction
    rename_i form
    obtain ⟨empty,step⟩ := Bool.and_eq_true_iff.mp ok
    have miss := Option.isNone_iff_eq_none.mp empty
    split at step
    · exact .range form miss (by assumption) (ih step)
    · rename_i h
      obtain ⟨ended,available⟩ := Bool.and_eq_true_iff.mp step
      obtain ⟨u,read⟩ := Option.isSome_iff_exists.mp available
      have e : ss = [] := by simpa using ended
      subst ss
      exact .element form miss (by simpa using h) read (.done _)

def suffixes (p : SourceProgram) : Option (List Bool) := do
  let r ← (readParallel given p).toOption
  let mut out := []
  for f in r.built.source.fns do
    for (pos,e) in typedExprs f do
      let [.node "atom" [.node "place" ks]] := e.kids | continue
      let some (key,held,a::s::rest) := placeBase? f pos (.node "place" ks) | continue
      if !hasNode a.kids "range_tail" then continue
      let root := rootFor r.built r.outer r.code.base.params r.input f key
      let some (.owned t) := (show Option MT from @startTy r.input.chapterSetting root held) | none
      out := suffixOK r t (s::rest) :: out
  return out

def guardedPage := pagedRead "let p = &a.inner.pages[0_u64];\n  if 2_u64 <= p^.len {\n    return p^[0_u64..2_u64][1_u64];\n  }\n  return 0_u64;"
def guardedWithoutPage := pagedRead "let p = &a.inner[0_u64..2_u64];\n  if 2_u64 <= p^.len {\n    return p^[0_u64..2_u64][1_u64];\n  }\n  return 0_u64;"
def sliceThenPage := bundle "fn main(p: &Array<Box<Paged<u8>>, 4>) -> result: unit reads(p) {\n  let w = &p^[1_u64..3_u64][0_u64].inner;\n  if 0_u64 < w^.len {\n    let a = &w^.pages[0_u64];\n  }\n  return unit;\n}\n"
def otherPage := bundle "fn main(p: &Array<Box<Paged<u8>>, 4>) -> result: unit reads(p) {\n  if 0_u64 < p^[1_u64].inner.len {\n    let a = &p^[1_u64..3_u64][0_u64].inner.pages[0_u64];\n  }\n  return unit;\n}\n"

-- A terminal .pages[i] needs no ordinary field transition on "pages".
theorem pageEnd {r : Parallel} {t : Ty} {s ix : Tree} {a : Tok} {n : String} {ks more : List Tree}
    (page : pageStep r.input.chapterSetting (.owned t) s = true)
    (absent : r.input.field (.owned t) "pages" = none)
    (empty : (indexedStep r s).bind StepRead.step = none)
    (shape : ix.kids = .leaf a :: .node n ks :: more)
    (plain : hasNode ix.kids "range_tail" = false)
    (cell : (indexedStep r ix).bind StepRead.subscript = some (r.input.cells.subscript t)) :
    Prefixes r (.owned t) [s,ix] :=
  .page page absent empty (.sub shape plain cell (.done _))

theorem noXorUnit {I : ChapterInput} {ws : List Owned} {t : MT}
    (typed : TypedAs I.chapterSetting [.owned Ty.unit,t] ws) :
    (tableOperation "ixor" [] ws).toOption = none := by
  obtain ⟨a,b,rfl,first,_⟩ := typedAs_two typed
  change I.typed a (.owned Ty.unit) = true at first
  have pair : int2? [a,b] = none := by
    cases a <;> try rfl
    cases ChapterInput.int_type first
  have facts (o : Op) (name : String) (family : OpFamily.ofSpelling? name = some (.op o))
      (row : ScalarRow) (rows : o.rows = [row]) (miss : row.decode o [] [a,b] = none) :
      (tableOperation name [] [a,b]).toOption = none := by
    simp [tableOperation,family,Op.apply,Op.domainAt,rows,miss]
    rfl
  exact facts .ixor _ rfl rowIxor rfl pair

private def expectList {α : Type} [BEq α] [Repr α] (actual expected : List α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"got {reprStr actual}, expected {reprStr expected}")

-- The writes of separate elements overlap, once the declaration of
-- array_filled types the array.
#eval expectList (flat.map check) [["sites"],["sites"],["sites"],["sites"],["sites"],["sites","state"],["sites","state"],
  ["sites","flow"],["sites"],["sites"],["sites"],["sites"]]
-- In case 4 (zero based), forming &xs reads no element [REF-1].
-- The later read through x remains outside the run.
#eval expectList (flat.map (fun p => ((readParallel given p).toOption.map fun r =>
    r.code.sites.map fun s => (s.fn,s.first,s.count)))) <|
  let pair := some [("main",[1],2)]
  let triple := some [("main",[1],3)]
  List.replicate 4 pair ++ [triple] ++ List.replicate 5 pair ++ [triple, triple]
#eval expectList (flat.map fun u => if check u == ["sites"] then Review2427Third.runSource u else none)
  [some 11,some 19,some 19,some 19,some 19,none,none,none,some 19,some 19,some 19,some 3]
#guard [0,1,2,4,5,6,7,8,10,11].all fun i => (flat[i]?).any fun p =>
  (prefixProbe p).isSome && (suffixes p).any fun l => !l.isEmpty && l.all id
#guard [Review2427Third.direct,throughRef,runParam].all fun p =>
  suffixes p == some [true,true,true]
-- A range of an element that a range selects is a range of that element [OP-4]: the
-- third program reads a[3][2], and the last one's offset is past its range's length.
#guard matrices.map check == [[],[],[],["state"]]
#guard (matrices[2]?).any fun p => Review2427Third.runSource p == some 17
#guard (matrices.take 2).all fun p => clean p && (prefixProbe p).isSome && Review2427Third.runSource p == some 17
#guard (matrices.drop 1).all fun p => (prefixProbe p).isSome && positional p != prefixProbe p
#guard structs.all fun p => clean p && (prefixProbe p).isSome && Review2427Third.runSource p == some 23
-- A fixed array's length is a stored word [TYPE-12], so both array
-- parameters are read, the nested one too. The length of a range is not.
#guard more.map check == [[],[],[],[],["partial"],[]]
#guard (more.take 2).all fun p =>
  ((prefixProbe p).any fun l => !l.isEmpty && !l.any id) &&
  ((suffixes p).any fun l => !l.isEmpty && l.all id)
#guard (more[3]?).any fun p => prefixProbe p == some [false]

#guard (controls[0]?).any fun p =>
  complete p && check p == ["FN-2","state"] && admission p resultLookup == ["row"]
#guard ((controls.drop 1).take 3).all clean
#guard ((controls.drop 2).take 2).map rowSummary ==
  [["+checked:i8,i8→Result<i8, Overflow>"],["%checked:i16,i16→Result<i16, DivError>"]]
#guard (controls[4]?).any fun p => check p == ["calls"] && projections p == ["fixed"] &&
  rowSummary p == ["/checked:i8,u32→-"] && (admission p resultLookup).isEmpty
#guard (controls.drop 5).map check == [[],["TYPE-6"],["TYPE-6"]]
#guard (controls.drop 5).map probe == [[],["list","packing","passed","TYPE-6"],["list","TYPE-6"]]

-- Real page selection before the slice. The last component of pageStepSeen
-- witnesses failure of the ordinary reachTy demanded by prefixProbe.
#guard complete guardedPage && clean guardedPage && Review2427Third.runSource guardedPage == some 13
#guard suffixes guardedPage == some [true,true,true]
#guard [guardedPage].append ([1,3].filterMap (fun i => pages[i]?)) |>.all fun p =>
  check p == [] && (prefixProbe p).isNone && (positional p).isNone &&
    pageStepSeen p == some [(true,true,true,true,true)]
#guard (pages[1]?).any fun p => Review2427Third.runSource p == some 1
#guard (pages[4]?).any fun p => check p == [] && prefixProbe p == some [false,true,false,true,false,true]
#guard (onPage[5]?).any fun p => check p == [] && Review2427Third.runSource p == some 2 && (prefixProbe p).isNone
#guard (onPage[6]?).any fun p => check p == [] && Review2427Third.runSource p == some 13 && (prefixProbe p).isSome
#eval expectList (pageCases.map check) [["flow"],[]]
#eval expectList ([guardedWithoutPage,sliceThenPage,otherPage].map check) [[],["flow"],["flow"]]

-- Isolate the failing transition by changing just the condition on reachTy.
-- This control only handles page selectors followed by one final index.
def pageControl (program : SourceProgram) : Option (List Bool) := do
  let r ← (readParallel given program).toOption
  let mut slots := []
  for f in r.built.source.fns do
    let bt ← bodyAt r.built f
    let bindings := bindingTypes r.built.source r.code.base.params r.params f
    for (name,t) in bindings do
      let some u := (show Option MT from t) | none
      match localAnswer bt f name with
      | some v => guard (v == u)
      | none => guard ((bindings.map Prod.fst).count name == 1)
    for (pos,e) in typedExprs f do
      let [.node "atom" [.node "place" ks]] := e.kids | continue
      let q := Tree.node "place" ks
      let some (key,held,steps) := placeBase? f pos q | continue
      let root := rootFor r.built r.outer r.code.base.params r.input f key
      let mut current ← @startTy r.input.chapterSetting root held
      let mut sliced := false
      for (s,i) in steps.zipIdx do
        let .owned ty := (show MT from current) | none
        let cell := indexedStep r s
        let range := hasNode s.kids "range_tail"
        match s.kids with
        | .leaf _ :: .node .. :: _ =>
          let slot := (cell.bind StepRead.subscript).isSome
          if sliced then
            guard (!slot)
          else
            let actual ← cell
            let expected := stepRead r.input.cells bt ty s
            guard (actual.subscript.isSome == expected.subscript.isSome)
          slots := slot :: slots
        | _ =>
          let actual ← cell
          if sliced then
            let [.leaf _,.leaf x] := s.kids | none
            guard (x.text == "len" && (r.input.field (.owned ty) "len").isNone)
            let some .elements := actual.measure | none
          else
            guard (actual.step == (stepRead r.input.cells bt ty s).step)
        if range then
          sliced := true
        else
          if sliced && (s.kids[1]?).any (fun | .node .. => true | _ => false) then
            current ← r.input.element (.owned ty)
          else if i + 1 < steps.length && !(pageStep r.input.chapterSetting current s) then
            let k ← wildStep s
            current ← reachTy r.input.chapterSetting current k
          sliced := false
  return slots
#guard (pageControl guardedPage).isSome
#guard [1,3].all fun i => (pages[i]?).any fun p => (pageControl p).isSome
end Kernel.Review2427Fourth
