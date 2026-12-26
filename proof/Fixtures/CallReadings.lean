import Whitefoot.StateReadingProof
import Whitefoot.StateCallsAgree
import Fixtures.CallViews

/-!
# Chapter 9's boundaries that are, and are not, the source's

`CallReading` holds of the second whole program, whose `main` calls `fill` and
`total`, with chapter 9's view of its functions written here by hand. The other
boundaries are of small programs and each has one thing altered: the clause of
`BoundaryRead` meant for it refuses it, and no other does.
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

/-- What chapter 9 reads of the program's types: none carries an invariant. -/
local instance : TypeSys MT where
  values _ _ := True
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads _ _ _ := []

/-- The program's functions with their boundaries. No judgment of a call reads
a body [FN-1], so none is given. -/
def functions : Prog MT RelClause := [
  { name := "fill", body := none
    boundary := { params := [⟨"values", .ref, .owned cells⟩, ⟨"count", .owned, .owned u64⟩, ⟨"base", .owned, .owned u64⟩],
                  results := [.owned .unit], row := [{ cat := .writes, root := "values", steps := [] }], waits := false, requires := [bounded],
                  ensures := [], supplied := false } },
  { name := "total", body := none
    boundary := { params := [⟨"values", .ref, .owned cells⟩], results := [.owned u64], row := [{ cat := .reads, root := "values", steps := [] }],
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
def unmet {σ : StateSetting} {T K : Type} [TypeSys T] [ContractReads K] [DecidableEq σ.Ty] (d : Tree) (sig : EntrySig σ)
    (tyOf : T → σ.Ty) (b : Boundary T K) : List String :=
  (if b.params.map (·.name) = (readFn d).params then [] else ["params"]) ++
  (if ∀ p ∈ b.params, (p.mode != .owned) = (readFn d).refParams.contains p.name ∧
      (p.mode == .rangeRef) = (writtenRanges d).any (·.1 == p.name) then [] else ["modes"]) ++
  (if ∀ p ∈ b.params, ∀ q ∈ sig.params, q.1 = p.name →
      (if q.2.2 then σ.referent q.2.1 else some q.2.1) = some (tyOf p.type) then [] else ["types"]) ++
  (if b.rowEntries .reads = writtenEffects d "reads" then [] else ["reads"]) ++
  (if b.rowEntries .writes = writtenEffects d "writes" then [] else ["writes"]) ++
  (if ((readFn d).refParams.all fun x =>
      samePaths ((writtenSig d sig).contractPaths x) (b.contractPaths x)) = true then [] else ["contract"])

local instance (d : TypeDecls) : DecidableEq (sourceStateSettingOf d).Ty :=
  inferInstanceAs (DecidableEq Whitefoot.Ty)

/-- What a boundary of the function `name` of a program does not meet, and
whether `callReading` refuses the program with the boundary: none where the
text does not read. `carried` gives the types' invariants, which the fixture's
reading of a tree leaves out. -/
def judged {T K : Type} [TypeSys T] [ContractReads K] (text name : String) (tyOf : T → Whitefoot.Ty) (b : Boundary T K)
    (carried : List (Whitefoot.Ty × String × Stated) := []) : Option (List String × Bool) :=
  (DeclaredPlaces.treeOf text).bind fun tree =>
    let decls := { typeDeclsOf tree with invariants := carried }
    let src := readSource tree
    let sp := sourceParams src (fnInfos tree src decls) decls
    let toSetting : T → (sourceStateSettingOf decls).Ty := tyOf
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
#guard judged text "shift" fixtureTy (shift [Probe.Calls.ent .reads "a" []]) == some (["writes"], false)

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

/-- What chapter 9 reads of the types: `Gauge`'s invariant reads both fields,
or, where `carries` is false, none is known. -/
@[instance_reducible]
def types (carries : Bool) : TypeSys Whitefoot.Ty where
  values _ _ := True
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads t x isRequirement :=
    if carries && t == gauge then
      ({ requirement := isRequirement, stated := under (.deref (.name x)) } : RelClause).reads
    else []

local instance : TypeSys Whitefoot.Ty := types true

/-- The clause `a^[i] <= 9`, or one of another element. -/
def below (i : Term) : Stated := .rel (.cmp .le (.index (.deref (.name "a")) i) (.lit 64 false 9))

/-- `lower`'s boundary, with the requirements given and `a` passed as `mode`. -/
def lower (reqs : List RelClause) (mode : PassMode := .ref) : Boundary Whitefoot.Ty RelClause :=
  { params := [⟨"a", mode, .array .u64 4⟩, ⟨"g", .ref, gauge⟩, ⟨"i", .owned, .int .u64⟩], results := [.int .u64],
    row := [{ cat := .reads, root := "a", steps := [] }, { cat := .writes, root := "g", steps := [.field "level"] }], waits := false,
    requires := reqs, ensures := [], supplied := false }

/-- What the declaration writes. The type of `g` gives the rest. -/
def owed : List RelClause := [requirement (below (.name "i"))]

#guard judged text "lower" id (lower owed) carried == some ([], true)
#guard judged text "lower" id (lower owed .rangeRef) carried == some (["modes"], false)
#guard judged text "lower" id (lower owed .owned) carried == some (["modes"], false)
-- The clause's read at another element.
#guard judged text "lower" id (lower [requirement (below (.lit 64 false 0))]) carried == some (["contract"], false)
-- The clauses the declaration writes alone: no invariant's read is there.
#guard
  letI := types false
  judged text "lower" id (lower owed) carried == some (["contract"], false)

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
  (twoWindows [{ cat := .reads, root := "a", steps := [step] }, { cat := .writes, root := "b", steps := [.measure m] }]).lengthsRead

#guard beside (.index "i") "len" && beside (.range "i" "j") "len"
-- A window part and a page name their slots by the length.
#guard [.part .last, .part .filled, .part .next, .part .free, .page "i"].all fun step => !beside step "len"
-- So does a segment, which is written as an element is: the setting's row tells the two apart.
#guard [(({ path := [], selection := .segment "i" } : RowRegion), false), ({ path := [.index "i"] }, true)].all
  fun (r, within) => within == (twoWindows [{ cat := .reads, root := "a", steps := [.index "i"] }, { cat := .writes, root := "b", steps := [.measure "len"] }]).lengthsRead
    (segmentAt (CallViews.LengthBesideElement.windows [r]) "grow")
-- Each other measure an element is looked up by is compared.
#guard ["cap", "head"].all fun m => !beside (.index "i") m && !beside (.range "i" "j") m && !beside (.part .last) m

-- A whole read holds every measure of its place, and a length one parameter
-- writes for itself asks nothing.
#guard (twoWindows [{ cat := .reads, root := "a", steps := [] }, { cat := .reads, root := "a", steps := [.part .last] }, { cat := .writes, root := "b", steps := [.measure "len"] }]).lengthsRead
#guard (twoWindows [{ cat := .reads, root := "a", steps := [.field "used"] }, { cat := .writes, root := "b", steps := [.part .next] },
  { cat := .writes, root := "b", steps := [.measure "len"] }]).lengthsRead
-- The other way round: `a` grows itself while `b` names its next slot.
#guard !(twoWindows [{ cat := .writes, root := "a", steps := [.measure "len"] }, { cat := .writes, root := "b", steps := [.part .next] }]).lengthsRead
-- A length inside another place of the parameter is not the one looked up by.
#guard !(twoWindows [{ cat := .reads, root := "a", steps := [.field "inner", .measure "len"] }, { cat := .reads, root := "a", steps := [.part .last] },
  { cat := .writes, root := "b", steps := [.measure "len"] }]).lengthsRead

end CallReadings
