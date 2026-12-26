import Fixtures.StateReadings

/-!
# Invariants read at no type

`StateReading` takes a header's invariants and an invariant statement as
their readings at some map from names to types, and does not say which.
Below, any reading it accepts stays accepted when both records are read at
the map that gives no name a type. That reading takes `values^.len` of an
`Array` as a field, which is no value, where the types of the program make it
the measure.
-/

namespace Kernel.UntypedInvariantReadings

variable {σ : StateSetting}

/-- A header's invariants with no name's type known. -/
def headersAtNoType (σ : StateSetting) (f : SourceFn) (q : SPos) : List HeaderInvariant :=
  match stmtAt f.body q with
  | some s =>
    (((s.stmt.kids.filter (·.prod == "header_invariant")).mapM RelRead.headerInvariant).getD []).map
      (HeaderInvariant.measures σ.toRelSetting fun _ => none)
  | none => []

/-- The same of an invariant statement. -/
def localAtNoType (σ : StateSetting) (f : SourceFn) (q : SPos) : Option LocalInvariant :=
  match stmtAt f.body q with
  | some s =>
    if s.stmt.prod = "invariant_stmt" then
      (RelRead.localInvariant s.stmt).map (LocalInvariant.measures σ.toRelSetting fun _ => none)
    else none
  | none => none

/-- What the parts give, with every invariant read at no type. -/
def atNoType (sp : SourceStateParams σ) : SourceStateParams σ :=
  { sp with headerInvariants := headersAtNoType σ, localInvariant := localAtNoType σ }

theorem stmtAt_of_mem {f : SourceFn} {x : SPos × Tree} (h : x ∈ statementsOf f) : stmtAt f.body x.1 = some x.2 := by
  obtain ⟨pos, _, hx⟩ := List.mem_filterMap.mp h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact hs

/-- Every true reading stays one with its invariants read at no type. -/
theorem reading_atNoType {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
    (h : StateReading src prm sp bound) : StateReading src prm (atNoType sp) bound where
  table := h.table
  operation := h.operation
  total := h.total
  occurrence := h.occurrence
  always := h.always
  derived := h.derived
  functions := h.functions
  functionKeys := h.functionKeys
  keys := h.keys
  entry := h.entry
  contract := h.contract
  declared := h.declared
  literals := h.literals
  types := ⟨h.types.1, h.types.2, h.types.3, h.types.4, h.types.5, h.types.6, h.types.7, h.types.8, h.types.9,
    h.types.10, h.types.11, h.types.12⟩
  places := ⟨h.places.1, h.places.2, h.places.3, h.places.4, h.places.5, h.places.6, h.places.7, h.places.8⟩
  rows := ⟨h.rows.1, h.rows.2, h.rows.3, h.rows.4, h.rows.5, h.rows.6, h.rows.7, h.rows.8, h.rows.9, h.rows.10⟩
  references := h.references
  states := h.states
  carried := h.carried
  headers := by
    intro f hf x hx
    obtain ⟨hs, _, read, _⟩ := h.headers f hf x hx
    refine ⟨hs, fun _ => none, read, ?_⟩
    show headersAtNoType σ f x.1 = _
    unfold headersAtNoType
    rw [stmtAt_of_mem hx]
    show (((x.2.stmt.kids.filter (·.prod == "header_invariant")).mapM RelRead.headerInvariant).getD []).map _ = _
    rw [read] <;> rfl
  locals := by
    intro f hf x hx
    have was := h.locals f hf x hx
    have reads : (atNoType sp).localInvariant f x.1 =
        if x.2.stmt.prod = "invariant_stmt" then
          (RelRead.localInvariant x.2.stmt).map (LocalInvariant.measures σ.toRelSetting fun _ => none)
        else none := by
      show localAtNoType σ f x.1 = _
      unfold localAtNoType
      rw [stmtAt_of_mem hx] <;> rfl
    by_cases hp : x.2.stmt.prod = "invariant_stmt"
    · rw [ite_eq_left hp] at was reads ⊢
      obtain ⟨i, _, read, _⟩ := was
      refine ⟨i, fun _ => none, read, ?_⟩
      rw [reads, read] <;> rfl
    · rw [ite_eq_right hp] at reads ⊢
      exact reads
  constants := h.constants

/-! ## An invariant the two maps read differently -/

/-- `i <= values^.len`, as its tokens read. -/
def bounded : HeaderInvariant := .rel "bounded" (.cmp .le (.name "i") (.field (.deref (.name "values")) "len"))

/-- What the program gives the two names: a reference to `Array<u64, 4>` and
the counter's `u64`. -/
def written (x : String) : Option MT :=
  if x == "values" then some (MT.ref (.one (.named (.prelude "Array") [.int 64 false] [.lit 4] [])))
  else if x == "i" then some (MT.owned (.int 64 false))
  else none

/-- Whether a header invariant is a comparison whose right side is a term. -/
def rightIs (t : Term) : HeaderInvariant → Bool
  | .rel _ (.cmp _ _ b) => b.beq t
  | _ => false

/-- At the program's types the right side is the array's measure; at no type
it stays a field. -/
theorem bounded_read :
    rightIs (.measure (.deref (.name "values")) "len") (bounded.measures secondCaseRelSetting written) = true ∧
      rightIs (.field (.deref (.name "values")) "len") (bounded.measures secondCaseRelSetting fun _ => none) = true ∧
      rightIs (.measure (.deref (.name "values")) "len") (bounded.measures secondCaseRelSetting fun _ => none) = false := by
  decide +kernel

/-- No type of the setting has a field, so the field the reading at no type
keeps has none, and the measure has one. -/
theorem sides_typed :
    (typeOf secondCaseRelSetting written (.field (.deref (.name "values")) "len")).isNone = true ∧
      (typeOf secondCaseRelSetting written (.measure (.deref (.name "values")) "len")).isSome = true := by
  decide +kernel

end Kernel.UntypedInvariantReadings
