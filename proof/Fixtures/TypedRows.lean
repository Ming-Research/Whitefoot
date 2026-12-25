import Fixtures.RowPrograms

/-!
# Rows that `TypedRowsEnd` and `FormedRowsEnd` speak of

The two open statements take conditions of a program: that its rows'
parameters and types agree (`SourceTypes.Sound`), that a row's walk finds no
fault over what its reads give, that its source is formed (`SourceFormed`) and
that the code leads to the row's point. Here each condition is proved of two
programs, at rows their runs reach, and there each statement's conclusion too
(`TypedRowEnds`, `FormedRowEnds`):

- the call row of a member of an overlap site, which stands outside the
  statement's own row;
- the header of a counted loop, which reads its binder and its endpoint, each
  a `u64`;
- a return whose expression applies an operation of the parameters.

What a row's reads give is written by hand (its tape): a counted loop's
endpoint is a binding chapter 7's view has no name for until #1942 changes the
row, so no view of the whole program gives the tapes yet.
-/

namespace Probe.TypedRows

open Kernel RowPoints

/-! ## The runs reach the rows -/

theorem member_reached : Reached calls overlapTaken.unordered memberPt :=
  reached_of_within (n := 8) (by decide +kernel)

theorem return_reached : Reached calls ({} : Env).unordered returnPt :=
  reached_of_within (n := 20) (by decide +kernel)

theorem header_reached : Reached loops ({} : Env).unordered headerPt :=
  reached_of_within (n := 20) (by decide +kernel)

/-! ## What the rows end with -/

/-- The row after its first two reads give two words. -/
def after (row : Row SourcePt) (a b : Int) : Row SourcePt :=
  match row with
  | .read _ k =>
    match k (.owned (.int 64 false a)) with
    | .read _ k' => k' (.owned (.int 64 false b))
    | r => r
  | r => r

/-- The header reads the binder and the upper endpoint, and enters the body or
leaves the loop. -/
theorem header_row (act : ActId) : loops.rowAt headerPt act =
    .read (Place.binding act (binderName "index" [1, 0])) fun i =>
      .read (Place.binding act (hiddenName "upper" [1])) fun u =>
        match i, u with
        | .owned (.int 64 false iv), .owned (.int 64 false uv) =>
          if iv < uv then after (loops.rowAt headerPt act) 0 1 else after (loops.rowAt headerPt act) 0 0
        | _, _ => .outside "a counted loop binder that is no u64" := by
  kernel_rfl

theorem enters (act : ActId) : calm (after (loops.rowAt headerPt act) 0 1) = true := by kernel_rfl
theorem leaves (act : ActId) : calm (after (loops.rowAt headerPt act) 0 0) = true := by kernel_rfl

/-- The kinds of the header's two reads. -/
def words : Tape Cell := [some (.value .word), some (.value .word)]

theorem word_of {h : Held} (admits : Kind.admitsAt cells (some (.value Cell.word)) h) :
    ∃ z, h = .owned (.int 64 false z) := by
  obtain ⟨v, rfl, fit⟩ := Kind.admits_value admits
  obtain ⟨z, rfl, _⟩ := Owned.isInt_iff.mp ((word_fits v).mp fit)
  exact ⟨z, rfl⟩

theorem header_ends (act : ActId) : Ends words (loops.rowAt headerPt act) := by
  have inside := calm_ends (tape := []) (enters act)
  have outside := calm_ends (tape := []) (leaves act)
  rw [header_row]
  refine ⟨.read _ _ _ _ fun i hi => .read _ _ _ _ fun u hu => ?_, .read _ _ fun i => .read _ _ fun u => ?_,
    .read _ _ fun i => .read _ _ fun u => ?_⟩
  · obtain ⟨a, rfl⟩ := word_of hi
    obtain ⟨b, rfl⟩ := word_of hu
    show Goes cells [] (if a < b then after (loops.rowAt headerPt act) 0 1
      else after (loops.rowAt headerPt act) 0 0)
    split
    · exact inside.goes
    · exact outside.goes
  · split
    · split
      · exact inside.formed
      · exact outside.formed
    · exact .outside _ (by decide +kernel)
  · split
    · split
      · exact inside.begins
      · exact outside.begins
    · exact .outside _

theorem member_ends (act : ActId) : Ends [] (calls.rowAt memberPt act) :=
  calm_ends (by kernel_rfl)

theorem return_ends (act : ActId) : Ends [] (calls.rowAt returnPt act) :=
  calm_ends (by kernel_rfl)

/-! ## The conclusions there -/

/-- `TypedRowsEnd` at a member's call row: its conditions and its conclusion. -/
theorem member_typed : Reached calls overlapTaken.unordered memberPt ∧
    types.Sound cells calls.base.params calls.base.source ∧
    ∀ act, (codeWalk types cells calls memberPt act).sound [] = true ∧ TypedRowEnds types cells calls memberPt act [] :=
  ⟨member_reached, sound _,
    fun act => ⟨by kernel_rfl, typed_ends (member_ends act) (by kernel_rfl) (by kernel_rfl)⟩⟩

/-- `TypedRowsEnd` at the header that reads a `u64` endpoint. -/
theorem header_typed : Reached loops ({} : Env).unordered headerPt ∧
    types.Sound cells loops.base.params loops.base.source ∧
    ∀ act, (codeWalk types cells loops headerPt act).sound words = true ∧
      TypedRowEnds types cells loops headerPt act words :=
  ⟨header_reached, sound _,
    fun act => ⟨by kernel_rfl, typed_ends (header_ends act) (by kernel_rfl) (by kernel_rfl)⟩⟩

/-- `TypedRowsEnd` at a row that applies an operation. -/
theorem return_typed : Reached calls ({} : Env).unordered returnPt ∧
    types.Sound cells calls.base.params calls.base.source ∧
    ∀ act, (codeWalk types cells calls returnPt act).sound [] = true ∧ TypedRowEnds types cells calls returnPt act [] :=
  ⟨return_reached, sound _,
    fun act => ⟨by kernel_rfl, typed_ends (return_ends act) (by kernel_rfl) (by kernel_rfl)⟩⟩

-- The walk is no formality: an endpoint of another type is a fault.
#guard (codeWalk types cells loops headerPt ([], 0)).sound [some (.value .word), some (.value .byte)] != true

/-! ## The sources are formed -/

theorem calls_formed : SourceFormed calls.base.params calls.base.source := by
  obtain ⟨toks, parses⟩ := overlapCaseParses
  exact formed_of parses (by decide +kernel) (by decide +kernel)

theorem loops_formed : SourceFormed loops.base.params loops.base.source := by
  obtain ⟨toks, parses⟩ := firstCaseParses
  exact formed_of parses (by decide +kernel) (by decide +kernel)

/-- `FormedRowsEnd` at a member's call row: its conditions and its
conclusion. -/
theorem member_formed : SourceFormed calls.base.params calls.base.source ∧ Arrives calls memberPt ∧
    ∀ act, FormedRowEnds calls memberPt act :=
  ⟨calls_formed, member_reached.arrives, fun act => formed_ends (member_ends act)⟩

/-- `FormedRowsEnd` at a row that reads. -/
theorem header_formed : SourceFormed loops.base.params loops.base.source ∧ Arrives loops headerPt ∧
    ∀ act, FormedRowEnds loops headerPt act :=
  ⟨loops_formed, header_reached.arrives, fun act => formed_ends (header_ends act)⟩

end Probe.TypedRows
