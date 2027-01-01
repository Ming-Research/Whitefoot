module

public import Whitefoot.FirstCase
public import Whitefoot.SiteSelection

/-!
# The first case of automatic overlap: its statements

The conformance case
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf` calls a
function twice in a row, each call writing one local binding through a
reference, `left` with 3 and `right` with 5, then exits with status 0 when
they sum to 8. The judgment of [PAR-1], read from its tree
(`SiteSelection.lean`), permits the two calls to overlap. This file states, of
that one program: that its bytes derive one tree and the model's judgments
accept it; that the sites the judgment derives are exactly the run of its two
`let` statements and that of its two calls, and that two controls, the same
program with both calls writing `left` and with the later call's value
argument reading `right`, have no site of the calls;
that the views of that site are separated and its every choice permitted;
and, of every execution of its code with that site, under every
environment, whether the environment takes the site or not: that no strand
is stuck and no race occurs, that every execution can end, and ends with
status 0 where the host does not terminate it, that its final machines the
host did not end are those of the source executed in order, statement by
statement, with the same stores, ends and external history, and the
converse; that every machine it reaches has the external history of a
machine the in-order execution reaches; that both members return where the
host does not terminate the execution; and that the overlap shows, some
machine holding 5 in `right` while `left` still holds 0, which no in-order
machine holds.

The host may terminate an execution at any step, with a status of its own
[HOST-2]. The statements of an end, of the final machines and of the members
say nothing of an execution it terminates: there the status is the host's,
the members may not have run, and the store need not be one the source in
order reaches, since the host may terminate an execution that has taken the
site after the later call's write and before the earlier call's. The
statement of the external history speaks of every execution, the terminated
ones included.

The choice these statements speak of is the one at the site of the two calls:
the case's code (`overlapCaseCode`) has that site alone. The two `let`
statements are a site too (`overlapCaseLets`), whose overlap is outside these
statements.

Every statement here is proved. `OverlapCaseProof/Parses.lean` proves the
case's parse and acceptance, its site, its permission and both controls'
refusal, and `OverlapCaseProof/Choice.lean` the two premises of part L12 at
its code, from their forms for every code with sites from a source
(`SourceSitesProof.lean`) (item #1227). The statements about the
executions, from `OverlapCaseSafe` on, are proved in
`OverlapCaseResults.lean` from the kernel's walks of `OverlapCaseWalk.lean`
(item #1228). `Fixtures/OverlapCase.lean` keeps the runs that check more
than the statements say.
`research/investigations/places-and-progress/OVERLAP-CASE.md` lists each
statement with the item that proves it and its evidence. The program's
tree, and the controls', are literals, computed once from the bytes by the
model's own judgment (`lit%`), as the first concurrent case's is
(`FirstCase.lean`), and so are their bytes;
`lake exe runs` compares the literal bytes with the file and the literal
tree with the judgment's tree, and runs the code under both choices to its
status. The site the statements name is a literal too, `overlapCaseSites`,
which `OverlapCaseSites` says is the one the judgment derives, so that the
kernel runs the code without deriving it again at each step. The rows run
with the first concurrent case's parameters (`firstCaseParams`).
-/

@[expose] public section


namespace Kernel

/-- The lines of `tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf`,
without their line ends. -/
def overlapCaseLines : List String := [
  "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  set slot^ = value;",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let left = 0_u64;",
  "  let right = 0_u64;",
  "  store(slot: &left, value: 3_u64);",
  "  store(slot: &right, value: 5_u64);",
  "  let sum = left +wrap right;",
  "  if sum == 8_u64 {",
  "    return std::process::exit_status(code: 0_u8);",
  "  }",
  "  return std::process::exit_status(code: 1_u8);",
  "}"
]

/-- The first control: the case with both calls writing `left`. The
compiler's test `the_first_overlap_case_control_writing_one_binding_is_denied`
holds the same lines. -/
def sameBindingLines : List String :=
  overlapCaseLines.map fun l =>
    if l == "  store(slot: &right, value: 5_u64);" then "  store(slot: &left, value: 5_u64);" else l

/-- The second control: the case with the earlier call writing `right` and
the later call's value argument reading it. The compiler's test
`the_first_overlap_case_control_reading_an_operand_is_denied` holds the same
lines. -/
def operandReadLines : List String :=
  overlapCaseLines.map fun l =>
    if l == "  store(slot: &left, value: 3_u64);" then "  store(slot: &right, value: 1_u64);"
    else if l == "  store(slot: &right, value: 5_u64);" then "  store(slot: &left, value: right);"
    else l

/-- The case's bytes, as a literal. -/
def overlapCaseBytes : Bytes := nats% linesBytes overlapCaseLines

/-- The first control's bytes, as a literal. -/
def sameBindingBytes : Bytes := nats% linesBytes sameBindingLines

/-- The second control's bytes, as a literal. -/
def operandReadBytes : Bytes := nats% linesBytes operandReadLines

/-- The items of the case's derivation tree, as a literal. -/
def overlapCaseItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes overlapCaseLines))

/-- The case's derivation tree. -/
def overlapCaseTree : Tree := .node "program" (CTree.toTreeList overlapCaseItems)

/-- The items of the first control's derivation tree, as a literal. -/
def sameBindingItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes sameBindingLines))

/-- The items of the second control's derivation tree, as a literal. -/
def operandReadItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes operandReadLines))

/-- The case as the judgments and the rows read it. -/
def overlapCaseSource : Source := readSource overlapCaseTree

/-- The first control as the judgment reads it. -/
def sameBindingSource : Source := readSource (.node "program" (CTree.toTreeList sameBindingItems))

/-- The second control as the judgment reads it. -/
def operandReadSource : Source := readSource (.node "program" (CTree.toTreeList operandReadItems))

/-- The parameters the rows and the judgment of the case read: the first
concurrent case's, each standing in for the part that will give it. Every
binding of the case holds a `u64` or `unit`, whose release has no other effect
[EXEC-6], so an edge lists none: with them listed the walks of the choice that
takes the site pass 40 328 machines. -/
def overlapCaseParams : RowParams := { firstCaseParams with release := fun _ _ _ => [] }

/-- The case's code with no site: the construct table's rows over its
source, its statements executed in order. -/
def overlapCasePlainCode : SourceCodeK := { source := overlapCaseSource, params := overlapCaseParams }

/-- The site the judgment derives for the case: the run of its two calls,
the statements at index 2 and 3 of `main`'s body. -/
def overlapCaseSites : List SourceSite := [{ fn := "main", first := [2], count := 2 }]

/-- The case's code with its site. -/
def overlapCaseCode : SiteCode := ⟨overlapCasePlainCode, overlapCaseSites⟩

/-- The choice that takes every site. -/
def overlapTaken : Env := { overlap := fun _ _ => true }

/-- The place of `left` in the entry's first activation. -/
def overlapCaseLeft : Place := Place.binding ([], 0) (binderName "left" [0])

/-- The place of `right` in the entry's first activation. -/
def overlapCaseRight : Place := Place.binding ([], 0) (binderName "right" [1])

/-- The case's bytes derive one tree, `overlapCaseTree`, by the syntactic
stages of chapter 3 [GRAM-1, GRAM-2]. -/
def OverlapCaseParses : Prop :=
  ∃ toks, judgeRecord .source overlapCaseBytes = .derived overlapCaseTree toks

/-- The case is accepted as far as the model judges it, as the first
concurrent case is (`FirstCaseAccepted`): its bytes derive its tree, the
tree has no delivery GIVE-1 refuses, and chapter 12's judgments of starting
calls, atomic statements and shared objects, of which it has none, give no
rejection. -/
def OverlapCaseAccepted : Prop :=
  OverlapCaseParses ∧ giveFailures overlapCaseTree = [] ∧
    sourceRejections overlapCaseParams overlapCaseSource firstCaseTyping = []

/-- The run of the case's two `let` statements, a site too: neither reads what
the other declares [PAR-1]. The case's code (`overlapCaseCode`) leaves it out,
so that the case speaks of its calls alone. -/
def overlapCaseLets : SourceSite := { fn := "main", first := [0], count := 2 }

/-- The sites the judgment of [PAR-1] derives for the case are exactly the run
of its two `let` statements and that of its two calls, which is the case's. -/
def OverlapCaseSites : Prop :=
  sitesOf overlapCaseParams overlapCaseSource = overlapCaseLets :: overlapCaseSites

/-- The judgment of [PAR-1] permits the run of the case's two calls: it
permits the run of their views, each reading what its statement reads and
writes, its arguments' evaluations and its callee's effect row at its actuals
included. -/
def OverlapCasePermitted : Prop :=
  ∃ ms, SourceSite.members overlapCaseParams overlapCaseSource { fn := "main", first := [2], count := 2 } = some ms ∧
    (SiteView.run (ms.map (·.1))).permits (judgesOf overlapCaseParams overlapCaseSource ms) = true

/-- The judgment derives only the run of the `let` statements for the first
control, whose calls write one binding [PAR-1]. -/
def OverlapCaseSameBindingRefused : Prop :=
  sitesOf overlapCaseParams sameBindingSource = [overlapCaseLets]

/-- The judgment derives only the run of the `let` statements for the second
control, whose later call's value argument reads the binding the earlier call
writes: the evaluation of a statement's arguments is part of that statement
[PAR-1]. -/
def OverlapCaseOperandReadRefused : Prop :=
  sitesOf overlapCaseParams operandReadSource = [overlapCaseLets]

/-- The judgment's separations of the case's site hold of the places its
views stand for (`SeparationSound`), the premise of part L12's statements
that `separate` gives. -/
def OverlapCaseSeparationSound : Prop :=
  SeparationSound overlapCaseCode.judges overlapCaseCode.views siteDenotes

/-- Every choice of the implementation at the case's code is one the
judgment permits (`PermittedChoice`). -/
def OverlapCasePermittedChoice : Prop :=
  ∀ env, PermittedChoice overlapCaseCode.judges overlapCaseCode.views env

/-- No execution of the case's code with its site, under any environment
with every order open, whether it takes the site or not, has a stuck strand
or a race, and from every machine one reaches some execution ends: what
SAFE-1 and SAFE-3 state of an accepted program, of this one. -/
def OverlapCaseSafe : Prop :=
  ∀ env, SafeRuns overlapCaseCode env ∧
    ∀ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      ∃ m', Reaches overlapCaseCode env.unordered m m' ∧ Final overlapCaseCode env.unordered m'

/-- Every execution of the case's code with its site, under any environment
with every order open, that reaches a machine at which no source steps, and
that the host did not end by terminating it, has ended there with status 0
[EXEC-8]. It says nothing of an execution the host terminates: the host may
terminate it at any point, and the status it ends with is the host's
[HOST-2]. -/
def OverlapCaseEnds : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      Final overlapCaseCode env.unordered m → m.endedByHost = false →
        m.ended = some [(.owned (exitStatusValue 0))]

/-- Two final machines show alike: the same value at every root, the same
end, and the same external history as an execution that overlaps nothing
shows it (`Event.proj`). -/
def FinalsAlike (m m' : Machine SourcePt) : Prop :=
  SameStore m.store m'.store ∧ m.ended = m'.ended ∧
    (history m.trace).map Event.proj = (history m'.trace).map Event.proj

/-- The first statement about the case's results, the lead block of
"Overlap permission" and [PAR-1] of this program: taking its site changes no
observable. Under any environment with every order open, each final machine
of the case's code with its site that the host did not end is matched by a
final machine of the source executed in order, statement by statement
(`overlapCasePlainCode`), with the same store, end and external history
(`FinalsAlike`), and each final machine of the in-order execution that the
host did not end by one of the code with its site. It says nothing of an
execution the host terminates (`OverlapCaseHostHistory` does): the host may
terminate one that has taken the site between the two calls' writes, whose
store no execution of the source in order holds. -/
def OverlapCaseKeepsInOrder : Prop :=
  ∀ env : Env,
    (∀ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      Final overlapCaseCode env.unordered m → m.endedByHost = false →
      ∃ m₀, Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m₀ ∧
        Final overlapCasePlainCode env.unordered m₀ ∧ FinalsAlike m m₀) ∧
    (∀ m₀, Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m₀ →
      Final overlapCasePlainCode env.unordered m₀ → m₀.endedByHost = false →
      ∃ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m ∧
        Final overlapCaseCode env.unordered m ∧ FinalsAlike m m₀)

/-- The first statement in the form of `PermissionKeepsInOrder`, which
compares one code under two choices: each final machine of the case's code
under any environment that the host did not end is matched by a final
machine of the same code under that environment's choice that overlaps
nothing (`Env.inOrder`), and the converse. Like `OverlapCaseKeepsInOrder`,
it says nothing of an execution the host terminates. -/
def OverlapCaseKeepsInOrderOneCode : Prop :=
  ∀ env : Env,
    (∀ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      Final overlapCaseCode env.unordered m → m.endedByHost = false →
      ∃ m₀, Reaches overlapCaseCode env.inOrder.unordered (Machine.start overlapCaseCode) m₀ ∧
        Final overlapCaseCode env.inOrder.unordered m₀ ∧ FinalsAlike m m₀) ∧
    (∀ m₀, Reaches overlapCaseCode env.inOrder.unordered (Machine.start overlapCaseCode) m₀ →
      Final overlapCaseCode env.inOrder.unordered m₀ → m₀.endedByHost = false →
      ∃ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m ∧
        Final overlapCaseCode env.unordered m ∧ FinalsAlike m m₀)

/-- The second statement about the case's results, its external history at
every prefix [HOST-1]: every machine the case's code with its site reaches,
under any environment with every order open, final or not, has the end and
the external history of a machine the source executed in order reaches.
The case's only host event is the end of the execution, so this says that
nothing reaches the host before the end and the end is the in-order one, or
the host's termination, which ends an execution of the source in order
alike. -/
def OverlapCaseHostHistory : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      ∃ m₀, Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m₀ ∧
        m₀.ended = m.ended ∧ (history m₀.trace).map Event.proj = (history m.trace).map Event.proj

/-- Both members of the case's site return: at every final machine of its
code with its site that the host did not end, under any environment with
every order open, every member of a site whose permission was taken has
completed (`MembersComplete`). It says nothing of an execution the host
terminates, which it may do before either member has run [HOST-2]. -/
def OverlapCaseMembersReturn : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      Final overlapCaseCode env.unordered m → m.endedByHost = false → MembersComplete m

/-- A machine holds 5 in `right` while `left` still holds 0: the later
call's write has taken effect before the earlier call's. -/
def RightBeforeLeft (m : Machine SourcePt) : Prop :=
  m.store.get? overlapCaseLeft = some (.owned (.int 64 false 0)) ∧
    m.store.get? overlapCaseRight = some (.owned (.int 64 false 5))

/-- The overlap shows: under the choice that takes the site, some execution
reaches a machine at which the later call has written `right` while `left`
still holds 0, and no execution of the source in order, under any
environment, reaches one. -/
def OverlapCaseOverlapShows : Prop :=
  (∃ m, Reaches overlapCaseCode overlapTaken.unordered (Machine.start overlapCaseCode) m ∧ RightBeforeLeft m) ∧
    ∀ (env : Env) (m : Machine SourcePt),
      Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m → ¬ RightBeforeLeft m

end Kernel
