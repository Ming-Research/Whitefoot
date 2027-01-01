import Fixtures.StateReadings

/-!
# Readings of effect rows, calls and contracts that are not the source's

Each reading or setting here is one the library proves true
(`StateReadingProof.lean`) with one part changed, or a small program's of its
own that a parameter is misread of or that writes a call no rule admits, and
the condition on that part (`RowsRead`, `ArgumentsWritten`) refuses it.
-/

namespace StateReadingsTesting

open Kernel

/-! ## Multiple results of a library call -/

/-- The contract names a single packed result. The tuple binds its fields
in the order the library delivers them, even with different local names. -/
private def deliveredNames (names : Option (List String)) : List String :=
  let word := MT.owned (.int 64 false)
  let rel : RelSetting := { firstCaseRelSetting with
    field := fun _ f => match f with
      | "outcome" => some (0, word)
      | "next" => some (1, word)
      | "count" => some (2, word)
      | _ => none }
  let σ : StateSetting := { firstCaseStateSetting with toRelSetting := rel }
  let d : DeclaredFn σ := {
    params := [], contract := { params := [], result := "packed", requires := [], ensures := [] }
    resultTy := MT.owned exitStatusTy, ctx := { results := [("packed", MT.owned exitStatusTy)] }
    packedResults := names }
  d.listNames

#guard deliveredNames none == ["packed"]
#guard deliveredNames (some ["outcome", "next", "count"]) == ["outcome", "next", "count"]
#guard (deliveredNames (some ["outcome", "count", "next"])).isEmpty
#guard (deliveredNames (some ["outcome", "missing", "count"])).isEmpty

/-! ## A postcondition no declaration writes -/

/-- `0 == 1`. -/
def falsity : Ensures := { route := none, body := .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 1)) }

/-- `std::process::exit_status`. -/
def exitName : String := "std::process::exit_status"

/-- `std::process::exit_status` with `0 == 1` as a postcondition; appendix B
declares it with no contract. -/
def promising : DeclaredFn firstCaseStateSetting :=
  { params := ["code"], contract := { params := ["code"], result := "result", requires := [], ensures := [falsity] },
    resultTy := MT.owned exitStatusTy,
    ctx := { params := [("code", MT.owned (.int 8 false))], results := [("result", MT.owned exitStatusTy)] } }

/-- The first case's reading with that declaration of
`std::process::exit_status`, which `main` calls. -/
def postulated : SourceStateParams firstCaseStateSetting :=
  let sp := stateParamsOf firstCaseParams firstCaseSource
  { sp with declared := fun name => if name == exitName then some promising else sp.declared name }

/-- What a call of `std::process::exit_status` is given. -/
def promisingCall : CallInfo firstCaseStateSetting :=
  { callee := exitName, contract := promising.contract, values := [], result := "", resultTy := promising.resultTy,
    ctx := promising.ctx, site := "" }

/-- No reading of the program: a caller is told `0 == 1` after a call whose
declaration promises nothing, and the row returns [CALL-6, PRE-1]. -/
theorem postulated_not_reading (bound : List (String × Owned)) :
    ¬ StateReading firstCaseSource firstCaseParams postulated bound := by
  intro reading
  have declared : postulated.declared exitName = some promising := by
    show (if (exitName == exitName) = true then some promising
      else (stateParamsOf firstCaseParams firstCaseSource).declared exitName) = some promising
    exact ite_eq_left (beq_self_eq_true _)
  have elsewhere : firstCaseSource.fn? exitName = none := by
    have h : (firstCaseSource.fn? exitName).isNone = true := by decide +kernel
    exact Option.isNone_iff_eq_none.mp h
  have promised := (reading.rows.supplied promisingCall promising declared elsewhere rfl rfl rfl [] [.int 8 false 0]
    (exitStatusValue 0)
    [{ name := "code", root := .constant "code", held := .owned (.int 8 false 0), ty := MT.owned (.int 8 false) }]
    { name := "result", root := .constant "result", held := .owned (exitStatusValue 0), ty := MT.owned exitStatusTy }
    {} [] rfl rfl rfl
    (fun e he => by
      cases List.mem_singleton.mp he
      show typedHeld firstCaseStateSetting (.owned (.int 8 false 0)) (MT.owned (.int 8 false)) = true
      decide +kernel)
    ⟨rfl, rfl, exitStatusValue 0, rfl, exitStatus_typed 0⟩ rfl
    (fun _ ty k h => by
      have none_ : (none : Option (MT × Option Int)) = some (ty, k) := h
      cases none_)
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ _ h => by
      rw [invariantPositions_none (σ := firstCaseStateSetting) (fun _ => rfl)] at h
      exact absurd h List.not_mem_nil)).1 falsity
    (show falsity ∈ [falsity] from List.mem_singleton.mpr rfl)
  have apart : (some (Kernel.Cmp.eval .eq 0 1) : Option Bool) = some true := promised
  exact absurd apart (by decide +kernel)

/-! ## A setting whose rows, calls or runs are not the source's -/

/-- The conditions on a row's writes, its reads and its parameters to runs,
decided. -/
theorem writes_of_rows {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (rows : RowsRead src prm sp) : (src.decls.all (writesRead σ)) = true := by
  refine List.all_eq_true.mpr fun d hd => ?_
  unfold writesRead
  by_cases hp : d.prod = "fn_decl"
  · rw [decide_eq_true (rows.writes d hd hp), Bool.or_true]
  · rw [bne_iff_ne.mpr hp, Bool.true_or]

theorem reads_of_rows {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (rows : RowsRead src prm sp) (x : String) : (src.decls.all fun d => readsRead σ d x) = true := by
  refine List.all_eq_true.mpr fun d hd => ?_
  unfold readsRead
  by_cases hp : d.prod = "fn_decl"
  · rw [decide_eq_true (rows.reads d hd hp x), Bool.or_true]
  · rw [bne_iff_ne.mpr hp, Bool.true_or]

theorem ranges_of_rows {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (rows : RowsRead src prm sp) : (src.decls.all (rangesRead sp)) = true := by
  refine List.all_eq_true.mpr fun d hd => ?_
  unfold rangesRead
  by_cases hp : d.prod = "fn_decl"
  · cases he : sp.entry (readFn d) with
    | none => rw [Option.all_none, Bool.or_true]
    | some sig => rw [Option.all_some, decide_eq_true (rows.ranges d hd hp sig he), Bool.or_true]
  · rw [bne_iff_ne.mpr hp, Bool.true_or]

/-- The second case's setting, in which no function writes through a
reference. The source declares `fill` with `writes(values)`. -/
def unwritten : StateSetting := { secondCaseStateSetting with rowWrites := fun _ => [] }

/-- The same with no function reading through one. The source declares
`total` with `reads(values)`. -/
def unread : StateSetting := { secondCaseStateSetting with rowPaths := fun _ _ => [] }

/-- The same with every function in one component. No function of the source
calls one that calls it. -/
def entangled : StateSetting := { secondCaseStateSetting with component := fun _ => ["fill", "total", "main"] }

/-- No reading over a setting whose rows write nothing is true of the second
case: a caller would be told that `fill` changes nothing it passes, and the
source's row says it may [EFF-1, EFF-5]. -/
theorem unwritten_not_reading (sp : SourceStateParams unwritten) (bound : List (String × Owned)) :
    ¬ StateReading secondCaseSource secondCaseParams sp bound := by
  intro reading
  have all := writes_of_rows reading.rows
  revert all
  decide +kernel

/-- Nor one whose rows read nothing: a call's reads would be compared with no
write of another argument. -/
theorem unread_not_reading (sp : SourceStateParams unread) (bound : List (String × Owned)) :
    ¬ StateReading secondCaseSource secondCaseParams sp bound := by
  intro reading
  have all := reads_of_rows reading.rows "values"
  revert all
  decide +kernel

/-- Nor one that puts `fill` in the component of `total`, which calls
nothing. -/
theorem entangled_not_reading (sp : SourceStateParams entangled) (bound : List (String × Owned)) :
    ¬ StateReading secondCaseSource secondCaseParams sp bound := by
  intro reading
  have found : (secondCaseSource.fns.any fun f => f.name == "total") = true := by decide +kernel
  obtain ⟨f, hf, hn⟩ := List.any_eq_true.mp found
  have none_ : (secondCaseSource.fns.all fun f => f.name != "total" || (calledFns secondCaseParams secondCaseSource f).isEmpty) =
      true := by
    decide +kernel
  rcases (reading.rows.component f hf "fill").mp 
      (show "fill" ∈ ["fill", "total", "main"] from List.mem_cons_self) with h | ⟨h, _⟩
  · rw [← h] at hn
    exact absurd hn (by decide +kernel)
  · have first : ∀ a b, Relation.TransGen (SourceCalls secondCaseParams secondCaseSource) a b →
        ∃ g, SourceCalls secondCaseParams secondCaseSource a g := by
      intro a b h
      induction h with
      | single h => exact ⟨_, h⟩
      | tail _ _ ih => exact ih
    obtain ⟨g, e, he, hname, hg⟩ := first _ _ h
    have empty := List.all_eq_true.mp none_ e he
    rw [hname, eq_of_beq hn] at empty
    have nil : calledFns secondCaseParams secondCaseSource e = [] := by simpa using empty
    rw [nil] at hg
    exact absurd hg List.not_mem_nil

/-- The lines of a program with an effect entry that a subscript ends, and one
that a name after a dot ends. -/
def entryLines : List String := [
  "fn put(v: &Array<u64, 4>, i: u64) -> result: unit writes(v[i]) contract {",
  "  requires i < 4_u64;",
  "} {",
  "  set v^[i] = 0_u64;",
  "  return unit;",
  "}",
  "",
  "fn size(v: &Array<u64, 4>) -> n: u64 reads(v.len) {",
  "  return v^.len;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- The items of its derivation tree, as a literal. -/
def entryItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes entryLines))

/-- Its source. -/
def entrySource : Source := readSource (.node "program" (CTree.toTreeList entryItems))

/-- The second case's setting with the cells `tc`, if any, a write of `put` that ends
in `written` and a read of `size` that ends in `length`. -/
def selecting (tc : Option (TypeCells MT)) (written length : SRowSelection) : StateSetting :=
  { secondCaseStateSetting with
    rangeCells := tc
    rowWrites := fun fn => if fn == "put" then [("v", { path := [], selection := written })] else []
    rowPaths := fun fn x => if fn == "size" && x == "v" then [{ path := [], selection := length }] else [] }

/-- The tokens of `v[i]` and `v.len` are also those of a segment and of a part
of a window, so comparing tokens refuses neither. -/
theorem entries_same_tokens (tc : TypeCells MT) :
    (entrySource.decls.all (writesRead (selecting (some tc) (.segment "i") (.window "len")))) = true ∧
      (entrySource.decls.all fun d => readsRead (selecting (some tc) (.segment "i") (.window "len")) d "v") = true := by
  have writes : ∀ d, writesRead (selecting (some tc) (.segment "i") (.window "len")) d =
      writesRead (selecting none (.segment "i") (.window "len")) d := fun _ => rfl
  have reads : ∀ d, readsRead (selecting (some tc) (.segment "i") (.window "len")) d "v" =
      readsRead (selecting none (.segment "i") (.window "len")) d "v" := fun _ => rfl
  rw [funext writes, funext reads]
  constructor <;> decide +kernel

/-- Each entry of a true reading selects what its tokens write at some type of
its parameter's referent. -/
theorem selects_of_reading {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reading : StateReading src prm sp bound) {name x : String} {r : RowRegion}
    (found : (src.fns.any (·.name == name)) = true) (entry : (x, r) ∈ σ.rowWrites name ∨ r ∈ σ.rowPaths name x) :
    ∃ t, r.Selects σ t := by
  obtain ⟨f, hf, hn⟩ := List.any_eq_true.mp found
  have hn' : f.name = name := eq_of_beq hn
  subst hn'
  obtain ⟨sig, he, _⟩ := reading.entry f hf
  obtain ⟨_, _, _, _, t, _, _, h⟩ := reading.rows.placed f hf sig he x r entry
  exact ⟨t, h⟩

/-- A setting that reads `writes(v[i])` as a segment is that of no true
reading where no type is one of segments, whatever types the reading gives:
an array's subscript selects an element [EFF-1, REF-4]. -/
theorem segment_not_reading (tc : TypeCells MT) (unsegmented : ∀ t, tc.segmented t = false) (length : SRowSelection)
    (sp : SourceStateParams (selecting (some tc) (.segment "i") length)) (bound : List (String × Owned)) :
    ¬ StateReading entrySource secondCaseParams sp bound := by
  intro reading
  obtain ⟨t, _, h⟩ := selects_of_reading reading (name := "put") (x := "v")
    (r := { path := [], selection := .segment "i" }) (by decide +kernel) (.inl (List.mem_singleton.mpr rfl))
  obtain ⟨tc', cells, segmented, _⟩ := (h t rfl).1
  have same : some tc = some tc' := cells
  cases same
  rw [unsegmented t] at segmented
  exact absurd segmented (by decide)

/-- Nor one that reads `reads(v.len)` as a part of a window: `len` is a
measure [WIN-2]. -/
theorem windowLength_not_reading (tc : TypeCells MT) (written : SRowSelection)
    (sp : SourceStateParams (selecting (some tc) written (.window "len"))) (bound : List (String × Owned)) :
    ¬ StateReading entrySource secondCaseParams sp bound := by
  intro reading
  obtain ⟨t, _, h⟩ := selects_of_reading reading (name := "size") (x := "v")
    (r := { path := [], selection := .window "len" }) (by decide +kernel) (.inr (List.mem_singleton.mpr rfl))
  obtain ⟨_, part, _, _, _, _, named, _⟩ := (h t rfl).1
  have none_ : (none : Option WinPart) = some part := named
  exact absurd none_ (by simp)

/-- The lines of a program whose function takes a reference to a run. -/
def runLines : List String := [
  "fn first(xs: &[u64]) -> r: u64 pure {",
  "  return 0_u64;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- The items of its derivation tree, as a literal. -/
def runItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes runLines))

/-- Its source. -/
def runSource : Source := readSource (.node "program" (CTree.toTreeList runItems))

/-- The first case's reading of that program enters `first` with no reference
to a run, so its elements would be read as a value's at one place. It is not
true of the program [REF-4]. -/
theorem unranged_not_reading (bound : List (String × Owned)) :
    ¬ StateReading runSource firstCaseParams (stateParamsOf firstCaseParams runSource) bound := by
  intro reading
  have all := ranges_of_rows reading.rows
  revert all
  decide +kernel

/-! ## A measure a contract names

`held` states its contract over `a^.len`. The tree writes a measure as it writes
a field, so a reading that keeps the field reads nothing of an array: the
signature tells the two apart [TYPE-12]. `below` compares with the length of a
named constant. -/

def heldLines : List String := [
  "const table: Array<u64, 4> =[2_u64, 5_u64, 9_u64, 12_u64];",
  "",
  "fn held(a: &Array<u64, 3>) -> made: u64 reads(a.len) contract {",
  "  requires a^.len > 0_u64;",
  "  ensures made == a^.len;",
  "} {",
  "  let n = a^.len;",
  "  return n;",
  "}",
  "",
  "fn below(i: u64) -> made: u64 pure contract {",
  "  requires i < table.len;",
  "} {",
  "  return i;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- The items of its derivation tree, as a literal. -/
def heldItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes heldLines))

/-- Its source. -/
def heldSource : Source := readSource (.node "program" (CTree.toTreeList heldItems))

/-- The last side of a clause that compares. -/
def lastSide : Stated → Option Term
  | .rel (.cmp _ _ b) => some b
  | _ => none

/-- The first side of it. -/
def firstSide : Stated → Option Term
  | .rel (.cmp _ a _) => some a
  | _ => none

/-- What `held`'s clauses compare: the requirement's first side and the
postcondition's last. -/
def compared (c : Contract) : List (Option Term) :=
  c.requires.map firstSide ++ c.ensures.map fun e => lastSide e.body

local instance : BEq Term := ⟨Term.beq⟩

/-- Whether each of those is a measure. -/
def measuresAll (c : Contract) : Bool :=
  (compared c).all fun
    | some (.measure ..) => true
    | _ => false

def heldRef : Term := .deref (.name "a")
def heldLen : List (Option Term) := [some (.measure heldRef "len"), some (.measure heldRef "len")]
def heldField : List (Option Term) := [some (.field heldRef "len"), some (.field heldRef "len")]

def heldReading : SourceStateParams secondCaseStateSetting := secondCaseStateParams heldSource

/-- The same with each contract as the tree writes it. -/
def unmeasured : SourceStateParams secondCaseStateSetting :=
  { heldReading with
    entry := fun f => (heldReading.entry f).map fun sig =>
      { sig with contract := ((secondCaseDecl heldSource f.name).bind writtenContract).getD sig.contract } }

/-- What the contract of the function of this name compares in a reading, and
in what the reading's types make of the declaration. -/
def contracts (sp : SourceStateParams secondCaseStateSetting) (name : String) :
    Option (List (Option Term)) × Option (List (Option Term)) :=
  match secondCaseDecl heldSource name with
  | some d => ((sp.entry (readFn d)).map fun sig => compared sig.contract, (readContract sp d).map compared)
  | none => (none, none)

#guard contracts heldReading "held" == (some heldLen, some heldLen)
#guard contracts unmeasured "held" == (some heldField, some heldLen)

/-- The reading that keeps the field is not true of the program. -/
theorem unmeasured_not_reading (bound : List (String × Owned)) :
    ¬ StateReading heldSource secondCaseParams unmeasured bound := by
  intro reading
  have found : (heldSource.decls.any fun d => d.prod == "fn_decl" && (readFn d).results.length == 1 &&
      !(((unmeasured.entry (readFn d)).map (·.contract)).map measuresAll ==
        (readContract unmeasured d).map measuresAll)) = true := by
    decide +kernel
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hr⟩, h⟩ := h
  rw [(reading.contract d hd hp hr).1] at h
  simp at h

/-- The second case's types with a named constant `table`, an array. -/
def tabled : RelSetting :=
  { secondCaseRelSetting with
    constant := fun x => if x == "table" then some (MT.owned (arrayTy (.int 64 false) 4), none) else none }

/-- What `below` compares its parameter with, its names typed in `σ`. -/
def belowSide (σ : RelSetting) (params : List (String × σ.Ty)) : Option Term :=
  ((secondCaseDecl heldSource "below").bind writtenContract).bind fun c =>
    (c.measures σ params none).requires.head?.bind lastSide

#guard belowSide tabled [("i", MT.owned (.int 64 false))] == some (.measure (.name "table") "len")
-- Where no constant has a type, the length is taken for a field.
#guard belowSide secondCaseRelSetting [("i", MT.owned (.int 64 false))] == some (.field (.name "table") "len")

/-- A setting in which the one type has these measures and a field `top`, and a
value of it a payload field `kept` of its own type in the variant `Full`. -/
def measured (names : List String) : RelSetting :=
  { secondCaseRelSetting with
    field := fun _ f => if f == "top" then some (0, MT.owned (.int 64 false)) else none
    payloadField := fun _ v f => if v == "Full" && f == "kept" then some (0, MT.owned Ty.bool) else none
    hasMeasure := fun t m => MT.agrees t (MT.owned Ty.bool) && names.contains m }

/-- How `x` with these last steps reads, where `x` has the type. -/
def named (names : List String) (steps : List String) : Term :=
  Term.measures (measured names) (fun x => if x == "x" then some (MT.owned Ty.bool) else none)
    (steps.foldl Term.field (Term.name "x"))

-- A ring's measures, a key set's, and a paged window's page count [MSR-1].
#guard ["len", "cap", "head"].all fun m => named ["len", "cap", "head"] [m] == .measure (.name "x") m
#guard ["len", "bytes"].all fun m => named ["len", "bytes"] [m] == .measure (.name "x") m
#guard named ["len", "cap", "pages.len"] ["pages", "len"] == .measure (.name "x") "pages.len"
-- A name that is no measure of the type stays a field.
#guard named ["len"] ["cap"] == .field (.name "x") "cap" && named ["len"] ["top"] == .field (.name "x") "top"
#guard named ["len"] ["pages", "len"] == .field (.field (.name "x") "pages") "len"

/-- What a contract's one postcondition compares last, the result `made` having
the type. -/
def promised (route : Option Route) (body : Term) : Option Term :=
  (((({ params := [], result := "made", requires := [],
        ensures := [{ route, body := .rel (.cmp .eq (.lit 64 false 0) body) }] } : Contract).measures
      (measured ["len"]) [] (some (MT.owned Ty.bool))).ensures.head?).map (·.body)).bind lastSide

#guard promised none (.field (.name "made") "len") == some (.measure (.name "made") "len")
-- What a route binds has the type of its payload field.
#guard promised (some { result := none, variant := "Full", binds := [{ field := "kept", bound := "k" }] })
  (.field (.name "k") "len") == some (.measure (.name "k") "len")
#guard promised (some { result := none, variant := "Empty", binds := [{ field := "kept", bound := "k" }] })
  (.field (.name "k") "len") == some (.field (.name "k") "len")

/-! ## A start whose arguments are not its function's parameters

`spawnOf` pairs the arguments a call writes with the parameters of its
function. One argument more would be left out of the pairs, and one less leaves a
parameter with none; a call writes one for each parameter [GRAM-8]. -/

/-- A program that starts a function of two parameters by the statement `start`. -/
def startLines (start : String) : List String := [
  "fn first(a: u64, b: u64) -> r: u64 pure {",
  "  return a;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  " ++ start,
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

def pairedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (startLines "let r = spawn first(a: 1_u64, b: 2_u64);")))
def longerItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (startLines "let r = spawn first(a: 1_u64, b: 2_u64, c: 3_u64);")))
def shorterItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (startLines "let r = spawn first(a: 1_u64);")))

def sourceOf (items : List CTree) : Source := readSource (.node "program" (CTree.toTreeList items))

/-- Whether each call of a function a row of the source evaluates writes an
argument for each parameter, as `ReadingFacts` decides it. -/
def argumentsPaired (src : Source) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun x => (rowExprs x.2.stmt).all (argumentsRead firstCaseParams src)

/-- The functions the source's rows start, with the number of arguments. -/
def started (src : Source) : List (String × Nat) :=
  src.fns.flatMap fun f => (statementsOf f).flatMap fun x => (rowExprs x.2.stmt).filterMap fun e =>
    (spawnOf firstCaseParams src e).map fun (g, args) => (g.name, args.length)

/-- What the condition asks is what is decided. -/
theorem paired_of_reading {sp : SourceStateParams firstCaseStateSetting} {src : Source}
    {bound : List (String × Owned)} (reading : StateReading src firstCaseParams sp bound) :
    argumentsPaired src = true := by
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun e he => ?_
  unfold argumentsRead
  split
  · rename_i ck kids
    split
    · rename_i name callee
      cases found : src.fn? name with
      | none => rfl
      | some g => exact beq_iff_eq.mpr (reading.arguments f hf x hx e he ck kids name g callee found)
    · rfl
  · rfl

/-- The start with an argument for each parameter is as the condition asks, and
starts the function with both. -/
theorem paired_arguments :
    argumentsPaired (sourceOf pairedItems) = true ∧ started (sourceOf pairedItems) = [("first", 2)] := by
  constructor <;> decide +kernel

/-- The start with one argument more starts the function too, its last argument
left out: no true reading of any program has it. -/
theorem longer_not_reading (sp : SourceStateParams firstCaseStateSetting) (bound : List (String × Owned)) :
    started (sourceOf longerItems) = [("first", 2)] ∧
      ¬ StateReading (sourceOf longerItems) firstCaseParams sp bound := by
  refine ⟨by decide +kernel, fun reading => ?_⟩
  have all := paired_of_reading reading
  revert all
  decide +kernel

/-- Nor has one the start with one argument less, which leaves a parameter with none. -/
theorem shorter_not_reading (sp : SourceStateParams firstCaseStateSetting) (bound : List (String × Owned)) :
    started (sourceOf shorterItems) = [("first", 1)] ∧
      ¬ StateReading (sourceOf shorterItems) firstCaseParams sp bound := by
  refine ⟨by decide +kernel, fun reading => ?_⟩
  have all := paired_of_reading reading
  revert all
  decide +kernel

end StateReadingsTesting
