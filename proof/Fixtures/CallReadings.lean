import Whitefoot.StateReadingProof
import Whitefoot.StateCallsAgree
import Fixtures.CallViews

/-!
# Chapter 9's boundaries that are, and are not, the source's

`CallReading` holds of the second whole program, whose `main` calls `fill` and
`total`, with chapter 9's view of its functions written here by hand. The other
boundaries are of small programs and each has one thing altered: the clause of
`BoundaryRead` meant for it refuses it, and no other does. An entry left out
is left out of the regions too, so two clauses refuse that boundary.
-/

namespace CallReadings

open Kernel

/-! ## The second whole program -/

section SecondCase

/-- `u64` and `Array<u64, 4>` as part L3's types. -/
def u64 : Ty := .int 64 false
def cells : Ty := arrayTy u64 4

/-- `fill`'s requirement as chapter 9 reads it. -/
def bounded : RelClause :=
  { requirement := true, stated := .rel (.cmp .le (.name "count") (.lit 64 false 4)), closed := ["count", "base"] }

/-- The program's functions with their boundaries. No judgment of a call reads
a body [FN-1], so none is given. -/
def functions : Prog MT RelClause := [
  { name := "fill", body := none
    boundary := { params := [⟨"values", .ref, .owned cells⟩, ⟨"count", .owned, .owned u64⟩, ⟨"base", .owned, .owned u64⟩],
                  results := [.owned .unit], row := [⟨.writes, "values", []⟩], waits := false, requires := [bounded],
                  ensures := [], supplied := false } },
  { name := "total", body := none
    boundary := { params := [⟨"values", .ref, .owned cells⟩], results := [.owned u64], row := [⟨.reads, "values", []⟩],
                  waits := false, requires := [], ensures := [], supplied := false } },
  { name := "main", body := none
    boundary := { params := [], results := [.owned exitStatusTy], row := [], waits := false, requires := [],
                  ensures := [], supplied := false } }]

/-- A type of part L3's as the setting's. -/
def tyOf (t : MT) : secondCaseStateSetting.Ty := t

/-- These boundaries are read from the program's source. -/
theorem secondCase_calls :
    CallReading secondCaseSource (secondCaseStateParams secondCaseSource) tyOf functions :=
  callReading_sound (by decide +kernel)

/-- The program is within the limit on lookups beside a measure. -/
theorem secondCase_lengths : LookupLengthsRead secondCaseStateSetting secondCaseSource functions = true := by
  decide +kernel

/-- So the two views of each function agree. -/
theorem functions_agree (bound : List (String × Owned)) {f : SourceFn} (hf : f ∈ secondCaseSource.fns)
    {b : Boundary MT RelClause} (hb : boundaryOf functions f.name = some b) :
    ∃ sig, (secondCaseStateParams secondCaseSource).entry f = some sig ∧ CallViewsAgree f.name sig tyOf b :=
  let ⟨sig, he, agrees, _⟩ := stateCallsAgree (secondCaseReadingTrue bound) secondCase_calls hf hb
  ⟨sig, he, agrees⟩

end SecondCase

/-! ## One thing altered -/

section Altered

open Fixture

/-- The clauses of `BoundaryRead` a boundary does not meet, by name. -/
def unmet {σ : StateSetting} {T K : Type} [ContractReads K] [DecidableEq σ.Ty] (d : Tree) (sig : EntrySig σ)
    (tyOf : T → σ.Ty) (b : Boundary T K) : List String :=
  (if b.params.map (·.name) = (readFn d).params then [] else ["params"]) ++
  (if ∀ p ∈ b.params, (p.mode != .owned) = (readFn d).refParams.contains p.name ∧
      (p.mode == .rangeRef) = (writtenRanges d).any (·.1 == p.name) then [] else ["modes"]) ++
  (if ∀ p ∈ b.params, ∀ q ∈ sig.params, q.1 = p.name →
      (if q.2.2 then σ.referent q.2.1 else some q.2.1) = some (tyOf p.type) then [] else ["types"]) ++
  (if b.rowEntries .reads = writtenEffects d "reads" then [] else ["reads"]) ++
  (if b.rowEntries .writes = writtenEffects d "writes" then [] else ["writes"]) ++
  (if b.regionsRead σ (readFn d).name then [] else ["regions"]) ++
  (if ((readFn d).refParams.all fun x =>
      samePaths ((writtenSig d sig).contractPaths x) (b.contractPaths x)) = true then [] else ["contract"])

/-- The regions a function's row reads and writes, each with its parameter. -/
structure Rows where
  reads : List (String × RowRegion) := []
  writes : List (String × RowRegion) := []

/-- The setting of a source's types with these rows of the one function judged,
or with the rows the fixture reads of the text, which name no part of a window,
page, segment or run. -/
def atRows (d : TypeDecls) (rows : Option Rows) : StateSetting :=
  { sourceStateSettingOf d with
    rowPaths := match rows with
      | some r => fun _ x => (r.reads.filter (·.1 == x)).map (·.2)
      | none => (sourceStateSettingOf d).rowPaths
    rowWrites := match rows with
      | some r => fun _ => r.writes
      | none => (sourceStateSettingOf d).rowWrites }

local instance (d : TypeDecls) (rows : Option Rows) : DecidableEq (atRows d rows).Ty :=
  inferInstanceAs (DecidableEq Whitefoot.Ty)

/-- What the fixture reads of a source, in the setting with these rows. -/
def paramsAt {d : TypeDecls} (rows : Option Rows) (sp : SourceStateParams (sourceStateSettingOf d)) :
    SourceStateParams (atRows d rows) :=
  { entry := fun f => (sp.entry f).map fun e =>
      { fn := e.fn, params := e.params, contract := e.contract, ctx := e.ctx, ranges := e.ranges }
    declared := fun x => (sp.declared x).map fun f =>
      { params := f.params, contract := f.contract, resultTy := f.resultTy, ctx := f.ctx }
    litTy := sp.litTy
    exprTy := sp.exprTy
    refOf := sp.refOf
    stateOf := sp.stateOf
    headerInvariants := sp.headerInvariants
    localInvariant := sp.localInvariant
    rowReading := fun _ _ _ => none }

/-- What a boundary of the function `name` of a program does not meet, and
whether `callReading` refuses the program with the boundary: none where the
text does not read. `carried` gives the types' invariants, which the fixture's
reading of a tree leaves out, and `rows` the regions of the function's row
where that reading does not tell them. -/
def judged {T K : Type} [ContractReads K] (text name : String) (tyOf : T → Whitefoot.Ty) (b : Boundary T K)
    (carried : List (Whitefoot.Ty × String × Stated) := []) (rows : Option Rows := none) :
    Option (List String × Bool) :=
  (DeclaredPlaces.treeOf text).bind fun tree =>
    let decls := { typeDeclsOf tree with invariants := carried }
    let src := readSource tree
    let sp := paramsAt rows (sourceParams src (fnInfos tree src decls) decls)
    let toSetting : T → (atRows decls rows).Ty := tyOf
    (src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name).bind fun d =>
      (sp.entry (readFn d)).map fun sig =>
        let one : Source := { src with decls := [d], fns := [readFn d] }
        (unmet d sig toSetting b, callReading one sp toSetting [{ name, boundary := b, body := none }])

/-! ### The view that leaves out a write

`CallViews.DroppedWrite` has a call that chapter 9 accepts on it and the
states' comparison refuses. -/

def fixtureTy : Probe.Calls.FTy → Whitefoot.Ty
  | .u64 => .int .u64
  | _ => .unit

open CallViews.DroppedWrite in
#guard judged text "shift" fixtureTy (shift written) == some ([], true)

open CallViews.DroppedWrite in
#guard judged text "shift" fixtureTy (shift [Probe.Calls.ent .reads "a" []]) == some (["writes", "regions"], false)

/-! ### A mode, a clause's read and an invariant's read

`lower` requires a bound of its array's element `i`, and its other parameter
is of a type that carries `g.level <= g.top`. -/

def text : String := DeclaredPlaces.program
  ("struct Gauge {\n  level: u64;\n  top: u64;\n  invariant under(g): g.level <= g.top;\n}\n\n" ++
    "fn lower(a: &Array<u64, 4>, g: &Gauge, i: u64) -> made: u64 reads(a), writes(g.level) contract {\n" ++
    "  requires i < 4_u64;\n  requires a^[i] <= 9_u64;\n} {\n  set g^.level = 0_u64;\n  return a^[i];\n}\n\n") []

def gauge : Whitefoot.Ty := .named ["Gauge"]

/-- The invariant the type carries, over its binder. -/
def under (x : Term) : Stated := .rel (.cmp .le (.field x "level") (.field x "top"))

def carried : List (Whitefoot.Ty × String × Stated) := [(gauge, "g", under (.name "g"))]

def requirement (s : Stated) : RelClause := { requirement := true, stated := s, closed := ["i"] }
def promise (s : Stated) : RelClause := { requirement := false, stated := s, results := ["made"], closed := ["i"] }

/-- The clause `a^[i] <= 9`, or one of another element. -/
def below (i : Term) : Stated := .rel (.cmp .le (.index (.deref (.name "a")) i) (.lit 64 false 9))

/-- `lower`'s boundary, with the clauses given and `a` passed as `mode`. -/
def lower (reqs posts : List RelClause) (mode : PassMode := .ref) : Boundary Whitefoot.Ty RelClause :=
  { params := [⟨"a", mode, .array .u64 4⟩, ⟨"g", .ref, gauge⟩, ⟨"i", .owned, .int .u64⟩], results := [.int .u64],
    row := [⟨.reads, "a", []⟩, ⟨.writes, "g", [.field "level"]⟩], waits := false,
    requires := reqs, ensures := posts, supplied := false }

/-- What the declaration writes, and what the type of `g` carries. -/
def owed : List RelClause := [requirement (below (.name "i")), requirement (under (.deref (.name "g")))]
def given : List RelClause := [promise (under (.deref (.name "g")))]

#guard judged text "lower" id (lower owed given) carried == some ([], true)
#guard judged text "lower" id (lower owed given .rangeRef) carried == some (["modes"], false)
#guard judged text "lower" id (lower owed given .owned) carried == some (["modes"], false)
-- The clause's read at another element.
#guard judged text "lower" id
  (lower [requirement (below (.lit 64 false 0)), requirement (under (.deref (.name "g")))] given) carried ==
    some (["contract"], false)
-- The clauses the declaration writes alone: no invariant's read is there.
#guard judged text "lower" id (lower [requirement (below (.name "i"))] []) carried == some (["contract"], false)

/-! ### The kinds of an entry's steps

One spelling writes a field, a measure and a part of a window, and one an
element and a segment. The row of `part` names the last element of a window
through `a`. The setting gives that region, and a boundary that takes the step
for a field leaves the part out of EFF-5's comparison. -/

/-- A function whose row is `row`, over two windows and two positions. -/
def rowText (row : String) : String := DeclaredPlaces.program
  ("fn part(a: &Array<u64, 4>, b: &Array<u64, 4>, i: u64, j: u64) -> made: u64 " ++ row ++
    " {\n  return 1_u64;\n}\n\n") []

/-- The boundary of that function with these entries. -/
def parted (reads : List (String × List RStep)) (writes : List (String × List RStep) := []) :
    Boundary Whitefoot.Ty RelClause :=
  { params := [⟨"a", .ref, .array .u64 4⟩, ⟨"b", .ref, .array .u64 4⟩, ⟨"i", .owned, .int .u64⟩, ⟨"j", .owned, .int .u64⟩],
    results := [.int .u64],
    row := (reads.map fun (x, steps) => ⟨.reads, x, steps⟩) ++ writes.map fun (x, steps) => ⟨.writes, x, steps⟩,
    waits := false, requires := [], ensures := [], supplied := false }

/-- The region `sel` of a referent. -/
def region (sel : SRowSelection) : RowRegion := { path := [], selection := sel }

def lastRows : Rows := { reads := [("a", region (.window "last")), ("a", region (.measure "len"))] }

#guard judged (rowText "reads(a.last), reads(a.len)") "part" id
  (parted [("a", [.part .last]), ("a", [.measure "len"])]) [] lastRows == some ([], true)
#guard judged (rowText "reads(a.last), reads(a.len)") "part" id
  (parted [("a", [.field "last"]), ("a", [.measure "len"])]) [] lastRows == some (["regions"], false)

/-! Each kind of entry that names slots by the length stands beside that length,
as EFF-1 asks, and a boundary with the same selections is the source's. A
segment is written as an element is, and its boundary says no more. -/

/-- The boundary with these entries through `a` is read from the declaration
with the row `row`, over the setting's regions `regions`. -/
def reads (row : String) (regions : List RowRegion) (steps : List (List RStep)) : Bool :=
  judged (rowText row) "part" id (parted (steps.map ("a", ·))) [] (some { reads := regions.map ("a", ·) }) ==
    some ([], true)

/-- The length beside another region. -/
def withLen (r : RowRegion) : List RowRegion := [r, region (.measure "len")]

#guard [WinPart.next, .last, .filled, .free].all fun w =>
  reads s!"reads(a.{partWord w}), reads(a.len)" (withLen (region (.window (partWord w)))) [[.part w], [.measure "len"]]
#guard reads "reads(a.pages[i]), reads(a.len)" (withLen (region (.page "i"))) [[.page "i"], [.measure "len"]]
#guard reads "reads(a[i]), reads(a.len)" (withLen (region (.segment "i"))) [[.index "i"], [.measure "len"]]
#guard reads "reads(a[i]), reads(a.len)" (withLen { path := [.index "i"] }) [[.index "i"], [.measure "len"]]
#guard reads "reads(a[i..j]), reads(a.len)" (withLen (region (.interval "i" "j"))) [[.range "i" "j"], [.measure "len"]]
-- Written entries carry their parameters, and a region of one is not one of the other.
#guard judged (rowText "writes(a.next), writes(b.len)") "part" id
  (parted [] [("a", [.part .next]), ("b", [.measure "len"])]) []
  (some { writes := [("a", region (.window "next")), ("b", region (.measure "len"))] }) == some ([], true)
#guard judged (rowText "writes(a.next), writes(b.len)") "part" id
  (parted [] [("a", [.part .next]), ("b", [.measure "len"])]) []
  (some { writes := [("b", region (.window "next")), ("b", region (.measure "len"))] }) == some (["regions"], false)
-- A length taken for a field, and an element of a run taken for the run.
#guard !reads "reads(a.len)" [region (.measure "len")] [[.field "len"]]
#guard !reads "reads(a[i..j])" [region (.interval "i" "j")] [[.index "i"]]

end Altered

/-! ## The limit on lookups beside a measure

`CallViews.LengthBesideElement` has a function that reads an element through
one parameter and writes the length through another: it is within the limit,
whether or not it reads `a.len` as well. -/

#guard (CallViews.LengthBesideElement.grow false).lengthsRead
#guard (CallViews.LengthBesideElement.grow true).lengthsRead

/-- A row over two windows `a` and `b`. -/
def twoWindows (row : EffRow) : Boundary Probe.Calls.FTy Probe.Calls.Clause :=
  Probe.Calls.bnd [Probe.Calls.refP "a", Probe.Calls.refP "b", Probe.Calls.valP "i"] row

/-- Reading `step` of `a` beside a write of `b`'s measure `m`. -/
def beside (step : RStep) (m : String) : Bool :=
  (twoWindows [⟨.reads, "a", [step]⟩, ⟨.writes, "b", [.measure m]⟩]).lengthsRead

#guard beside (.index "i") "len" && beside (.range "i" "j") "len"
-- A window part and a page name their slots by the length.
#guard [.part .last, .part .filled, .part .next, .part .free, .page "i"].all fun step => !beside step "len"
-- So does a segment, which is written as an element is: the setting's row tells the two apart.
#guard [(({ path := [], selection := .segment "i" } : RowRegion), false), ({ path := [.index "i"] }, true)].all
  fun (r, within) => within == (twoWindows [⟨.reads, "a", [.index "i"]⟩, ⟨.writes, "b", [.measure "len"]⟩]).lengthsRead
    (segmentAt (CallViews.LengthBesideElement.windows [r]) "grow")
-- Each other measure an element is looked up by is compared.
#guard ["cap", "head"].all fun m => !beside (.index "i") m && !beside (.range "i" "j") m && !beside (.part .last) m

-- A whole read holds every measure of its place, and a length one parameter
-- writes for itself asks nothing.
#guard (twoWindows [⟨.reads, "a", []⟩, ⟨.reads, "a", [.part .last]⟩, ⟨.writes, "b", [.measure "len"]⟩]).lengthsRead
#guard (twoWindows [⟨.reads, "a", [.field "used"]⟩, ⟨.writes, "b", [.part .next]⟩,
  ⟨.writes, "b", [.measure "len"]⟩]).lengthsRead
-- The other way round: `a` grows itself while `b` names its next slot.
#guard !(twoWindows [⟨.writes, "a", [.measure "len"]⟩, ⟨.writes, "b", [.part .next]⟩]).lengthsRead
-- A length inside another place of the parameter is not the one looked up by.
#guard !(twoWindows [⟨.reads, "a", [.field "inner", .measure "len"]⟩, ⟨.reads, "a", [.part .last]⟩,
  ⟨.writes, "b", [.measure "len"]⟩]).lengthsRead

end CallReadings
