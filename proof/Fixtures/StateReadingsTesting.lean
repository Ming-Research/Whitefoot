import Fixtures.StateReadings

/-!
# Readings of effect rows, calls and contracts that are not the source's

Each reading or setting here is one the library proves true
(`StateReadingProof.lean`) with one part changed, or a small program's of its
own that a parameter is misread of, and the condition on that part
(`RowsRead`) refuses it.
-/

namespace StateReadingsTesting

open Kernel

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
    {} () rfl rfl rfl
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

end StateReadingsTesting
