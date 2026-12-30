import Fixtures.RowPrograms
import Fixtures.DerivedSites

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

What a row's reads give is written by hand here (its tape). `FirstCaseTyped.lean`
takes the tapes of the second program from chapter 7's view of it.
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

/-- The header's row once it has chosen its edge: 0 enters the body and 1 leaves
the loop. -/
def chosen (k : Nat) : Row SourcePt :=
  match loops.base.source.fn? "main" with
  | some f =>
    match posInfo f [1] with
    | some pi =>
      match testTarget posInfo f [1] 2 [] pi.stmt k (testEdge f.body [1] pi.stmt pi.next k) with
      | some q => .finish (.goto { fn := "main", pos := q.1.1, phase := q.1.2 })
      | none => .outside whyNormalExit
    | none => .outside whyNormalExit
  | none => .outside whyNormalExit

/-- The header reads the binder and the upper endpoint, and chooses its edge by
them. -/
theorem header_row (act : ActId) : loops.rowAt headerPt act =
    .read (Place.binding act (binderName "index" [1, 0])) fun i =>
      .read (Place.binding act (hiddenName "upper" [1])) fun u =>
        match i, u with
        | .owned (.int 64 false iv), .owned (.int 64 false uv) => chosen (if iv < uv then 0 else 1)
        | _, _ => .outside "a counted loop binder that is no u64" := by
  kernel_rfl

theorem enters : calm (chosen 0) = true := by kernel_rfl
theorem leaves : calm (chosen 1) = true := by kernel_rfl

/-- The kinds of the header's two reads. -/
def words : Tape Cell := [some (.value .word), some (.value .word)]

theorem word_of {h : Held} (admits : Kind.admitsAt cells (some (.value Cell.word)) h) :
    ∃ z, h = .owned (.int 64 false z) := by
  obtain ⟨v, rfl, fit⟩ := Kind.admits_value admits
  obtain ⟨z, rfl, _⟩ := Owned.isInt_iff.mp ((word_fits v).mp fit)
  exact ⟨z, rfl⟩

theorem header_ends (act : ActId) : Ends words (loops.rowAt headerPt act) := by
  have inside := calm_ends (tape := []) enters
  have outside := calm_ends (tape := []) leaves
  rw [header_row]
  refine ⟨.read _ _ _ _ fun i hi => .read _ _ _ _ fun u hu => ?_, .read _ _ fun i => .read _ _ fun u => ?_,
    .read _ _ fun i => .read _ _ fun u => ?_⟩
  · obtain ⟨a, rfl⟩ := word_of hi
    obtain ⟨b, rfl⟩ := word_of hu
    show Goes cells [] (chosen (if a < b then 0 else 1))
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
    fun act => ⟨by kernel_rfl, typed_ends (member_ends act) (by kernel_rfl) (by decide +kernel) (by kernel_rfl)⟩⟩

/-- `TypedRowsEnd` at the header that reads a `u64` endpoint. -/
theorem header_typed : Reached loops ({} : Env).unordered headerPt ∧
    types.Sound cells loops.base.params loops.base.source ∧
    ∀ act, (codeWalk types cells loops headerPt act).sound words = true ∧
      TypedRowEnds types cells loops headerPt act words :=
  ⟨header_reached, sound _,
    fun act => ⟨by kernel_rfl, typed_ends (header_ends act) (by kernel_rfl) (by decide +kernel) (by kernel_rfl)⟩⟩

/-- `TypedRowsEnd` at a row that applies an operation. -/
theorem return_typed : Reached calls ({} : Env).unordered returnPt ∧
    types.Sound cells calls.base.params calls.base.source ∧
    ∀ act, (codeWalk types cells calls returnPt act).sound [] = true ∧ TypedRowEnds types cells calls returnPt act [] :=
  ⟨return_reached, sound _,
    fun act => ⟨by kernel_rfl, typed_ends (return_ends act) (by kernel_rfl) (by decide +kernel) (by kernel_rfl)⟩⟩

-- The walk is no formality: an endpoint of another type is a fault.
#guard (codeWalk types cells loops headerPt ([], 0)).sound [some (.value .word), some (.value .byte)] != true

/-! ## Returning to a loop header after its iterations -/

def fillSite : SiteCode :=
  { base := secondCaseCode, sites := [{ fn := "fill", first := [0], form := .loop }] }

def fillEnd : SourcePt := { fn := "fill", pos := [0], phase := loopLaunchPhase }
def endpoint : Tape Cell := [some (.value .word)]

-- The row reads the upper endpoint and writes the binder directly.
def returnsToHeader (c : SiteCode) (pt : SourcePt) (act : ActId) : Bool :=
  match c.rowAt pt act with
  | .read p k =>
    match k (.owned (.int 64 false 3)) with
    | .write b (.owned (.int 64 false v)) (.finish (.goto q)) =>
      p == Place.binding act (hiddenName "upper" pt.pos) &&
        b == Place.binding act (binderName "i" (pt.pos ++ [0])) && v == 3 && q == { pt with phase := 2 }
    | _ => false
  | _ => false

#guard returnsToHeader fillSite fillEnd ([], 0)
#guard (codeWalk types cells fillSite fillEnd ([], 0)).sound endpoint
#guard !(codeWalk types cells fillSite fillEnd ([], 0)).sound []
#guard !(codeWalk types cells fillSite fillEnd ([], 0)).sound [some (.value .byte)]

-- An ordinary update still reads the old value displaced by the assignment.
def fillUpdate : SourcePt := { fillEnd with phase := 3 }
#guard !(codeWalk types cells fillSite fillUpdate ([], 0)).sound endpoint
#guard (codeWalk types cells fillSite fillUpdate ([], 0)).sound words

-- Reach the first loop's end inside the run of two loops from DerivedSites.
open DerivedSites in
def nestedLoops : SiteCode :=
  let body := [array "a" 3, array "b" 3] ++ times 3 ["    set a[i] = i;"] ++ times 3 ["    set b[i] = i;"]
  siteCodeOf { params := secondCaseParams, source := mainOf body }

def atNestedEnd (m : Machine SourcePt) : Bool :=
  m.strands.any fun st =>
    match st.frames with
    | f :: _ =>
      match f.point.caller with
      | some (.member w) =>
        w.region == [2] && f.point.pos == [2] && f.point.phase == loopLaunchPhase &&
          returnsToHeader nestedLoops f.point f.act && (codeWalk types cells nestedLoops f.point f.act).sound endpoint
      | _ => false
    | [] => false

#guard anyWithin nestedLoops ({} : Env) atNestedEnd 60 (Machine.start nestedLoops)

-- A member's mark does not read a displaced value. The same assignment
-- outside the member still reads it under secondCaseParams.
def markingLoop : SiteCode :=
  siteCodeOf { params := secondCaseParams, source := DerivedSites.summing [] ["    set s = 7_u64;"] }

def atMark (m : Machine SourcePt) : Bool :=
  m.strands.any fun st =>
    match st.frames with
    | f :: _ =>
      let p := f.point
      p.inside.isSome && p.pos == [1, 0, 0] && p.phase == 0 && markingLoop.marks p.fn p.pos &&
        (codeWalk types cells markingLoop p f.act).sound [] &&
        !(plainWalk types cells markingLoop { p with caller := none } f.act).sound [] &&
        (plainWalk types cells markingLoop { p with caller := none } f.act).sound endpoint
    | [] => false

#guard anyWithin markingLoop ({} : Env) atMark 30 (Machine.start markingLoop)

-- [PAR-4] With adjacent writes, the inner run can mark x too. Reading
-- x immediately after its overwrite keeps that write out of the run,
-- so only the assignment to s marks a cell of the iteration.
def mixedMarks (between : List String) : SiteCode :=
  let body := ["    let x = 0_u64;", "    set x = 7_u64;"] ++ between ++ ["    set s = 7_u64;"]
  siteCodeOf { params := secondCaseParams, source := DerivedSites.summing [] body }

def seesOverwrite (code : SiteCode) (index : Nat) (mark : Bool) (m : Machine SourcePt) : Bool :=
  m.strands.any fun st =>
    match st.frames with
    | f :: _ =>
      let p := f.point
      let walk := codeWalk types cells code p f.act
      p.inside.isSome && (code.siteAt p).isNone && p.pos == [1, 0, index] && p.phase == 0 &&
        code.marks p.fn p.pos == mark && walk.sound [] == mark &&
        (mark || walk.sound endpoint)
    | [] => false

def overwriteReached (code : SiteCode) (index : Nat) (mark : Bool) : Bool :=
  anyWithin code ({} : Env) (seesOverwrite code index mark) 40 (Machine.start code)

#guard overwriteReached (mixedMarks []) 1 true
#guard overwriteReached (mixedMarks []) 2 true
#guard overwriteReached (mixedMarks ["    let y = x;"]) 1 false
#guard overwriteReached (mixedMarks ["    let y = x;"]) 3 true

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
