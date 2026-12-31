module

public meta import Whitefoot.FirstCase
public import Whitefoot.FirstCase

/-!
# The first case with a division in the started context's block

Two variants of the first concurrent case,
`tests/programs/bound_context_block_end.wf`, whose started context's atomic
block sets the shared state to `2_u64 / value^` instead of `2_u64`. In the
guarded variant the statement keeps its guard `value^ != 0_u64`, so the
block runs only once the state is not 0; in the unguarded variant the guard
is gone, and the block may run while the state is still 0. The division's
row of the operation table admits no divisor 0 [OP-17], so the machine
leaves a strand that divides by 0 stuck.

This file states, of the two programs, what their machines do: the
unguarded variant has a schedule whose started context is stuck at the
division while the state it holds is 0 (`UnguardedDivisionStuck`, proved in
`FirstCaseDivisionStuck.lean`); on the guarded variant, the started
context's step that begins its statement on that schedule leaves it waiting
at its guard while the state is 0 (`GuardedDivisionWaitsAtZero`, proved
there too); and no execution of the guarded variant, in any order of its
inputs, has a stuck strand, each one that ends and that the host did not
terminate ends with status 0, and from every machine it reaches one ends
(`GuardedDivisionSafe`, proved by a walk
of every interleaving in `FirstCaseDivisionWalk.lean`). Whether the checker
accepts either variant is chapter 11's judgment, which these statements do
not read.

Each variant is built as the first case is: its lines are the first case's
with the changed lines replaced, its tree a literal the model's judgment
computes from its bytes, and its code the construct table's rows over its
source with the first case's parameters. `FirstCaseProof/Division.lean`
proves, by the first case's route, that each variant's bytes derive its
literal tree (`GuardedDivisionParses`, `UnguardedDivisionParses`), so the
statements below speak of the tree their source derives.
`Fixtures/FirstCaseDivision.lean` checks natively that the lines differ from
the first case's only where said.
-/

@[expose] public section


namespace Kernel

/-- The first case's line that sets the state in the started context's
block. -/
def firstCaseSetLine : String := "    set value^ = 2_u64;"

/-- The first case's line that begins the started context's guarded atomic
statement. -/
def firstCaseGuardLine : String := "  atomic value = &cell when value^ != 0_u64 {"

/-- The line that sets the state to 2 divided by the state. -/
def divisionSetLine : String := "    set value^ = 2_u64 / value^;"

/-- The atomic statement's first line with no guard. -/
def unguardedAtomicLine : String := "  atomic value = &cell {"

/-- The guarded variant's lines: the first case's, with the block's
assignment dividing 2 by the state. -/
def guardedDivisionLines : List String :=
  firstCaseLines.map fun l => if l == firstCaseSetLine then divisionSetLine else l

/-- The unguarded variant's lines: the guarded variant's, with the atomic
statement's guard left out. -/
def unguardedDivisionLines : List String :=
  guardedDivisionLines.map fun l => if l == firstCaseGuardLine then unguardedAtomicLine else l

/-- The guarded variant's bytes, as a literal. -/
def guardedDivisionBytes : Bytes := nats% linesBytes guardedDivisionLines

/-- The items of the guarded variant's derivation tree, as a literal. -/
def guardedDivisionItems : List CTree :=
  lit% CTree.ofTreeList (judgedItems (linesBytes guardedDivisionLines))

/-- The guarded variant's derivation tree. -/
def guardedDivisionTree : Tree := .node "program" (CTree.toTreeList guardedDivisionItems)

/-- The unguarded variant's bytes, as a literal. -/
def unguardedDivisionBytes : Bytes := nats% linesBytes unguardedDivisionLines

/-- The items of the unguarded variant's derivation tree, as a literal. -/
def unguardedDivisionItems : List CTree :=
  lit% CTree.ofTreeList (judgedItems (linesBytes unguardedDivisionLines))

/-- The unguarded variant's derivation tree. -/
def unguardedDivisionTree : Tree := .node "program" (CTree.toTreeList unguardedDivisionItems)

/-- The guarded variant's bytes derive one tree, `guardedDivisionTree`, by
the syntactic stages of chapter 3 [GRAM-1, GRAM-2]. -/
def GuardedDivisionParses : Prop :=
  ∃ toks, judgeRecord .source guardedDivisionBytes = .derived guardedDivisionTree toks

/-- The unguarded variant's bytes derive one tree, `unguardedDivisionTree`,
by the syntactic stages of chapter 3 [GRAM-1, GRAM-2]. -/
def UnguardedDivisionParses : Prop :=
  ∃ toks, judgeRecord .source unguardedDivisionBytes = .derived unguardedDivisionTree toks

/-- The guarded variant's code: the construct table's rows over its source,
with the first case's parameters. -/
def guardedDivisionCode : SourceCodeK :=
  { source := readSource guardedDivisionTree, params := firstCaseParams }

/-- The unguarded variant's code: the construct table's rows over its
source, with the first case's parameters. -/
def unguardedDivisionCode : SourceCodeK :=
  { source := readSource unguardedDivisionTree, params := firstCaseParams }

/-- Why the machine stops a strand whose division's operands are outside
the row's domain (`tableOperation`, `OpTable.lean`). -/
def divisionDomainFails : String := "the domain of /'s row does not hold at its operands"

/-- The unguarded variant has a reachable machine, with every order open,
at which the started context holds the shared object `o` in its atomic
statement, the state of `o` holds 0, the root context's atomic statement has
not taken effect, and the started context's next step is stuck at the
division, whose divisor is 0. -/
def UnguardedDivisionStuck : Prop :=
  ∃ (m : Machine SourcePt) (o : ObjId) (st : Strand SourcePt),
    Reaches unguardedDivisionCode firstCaseEnv.unordered (Machine.start unguardedDivisionCode) m ∧
      m.strand? [0] = some st ∧ o ∈ st.holding ∧ StateHolds m o 0 ∧
      m.trace.toList.any (isAtomicEffectOf []) = false ∧
      stepStrand unguardedDivisionCode firstCaseEnv.unordered m [0] = .stop (.stuck divisionDomainFails)

/-- The guarded variant has a reachable machine, with every order open, at
which the started context has begun its atomic statement on `o`, the state
of `o` holds 0, the root context's atomic statement has not taken effect,
and the started context's next step waits at its guard. -/
def GuardedDivisionWaitsAtZero : Prop :=
  ∃ (m : Machine SourcePt) (o : ObjId),
    Reaches guardedDivisionCode firstCaseEnv.unordered (Machine.start guardedDivisionCode) m ∧
      AtAtomic m [0] o ∧ StateHolds m o 0 ∧
      m.trace.toList.any (isAtomicEffectOf []) = false ∧
      stepStrand guardedDivisionCode firstCaseEnv.unordered m [0] = .stop (.waits (.atomic o))

/-- No execution of the guarded variant, in any order of its inputs, has a
stuck strand; every machine it reaches at which no source steps, and that
the host did not end by terminating the execution, has ended with status 0;
and from every machine it reaches, some execution reaches a machine at which
no source steps. The second clause says nothing of an execution the host
terminates: the host may terminate it at any point, and the status it ends
with is the host's [HOST-2]. -/
def GuardedDivisionSafe : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches guardedDivisionCode env.unordered (Machine.start guardedDivisionCode) m →
      (∀ s why, stepStrand guardedDivisionCode env.unordered m s ≠ .stop (.stuck why)) ∧
      (Final guardedDivisionCode env.unordered m → m.endedByHost = false →
        m.ended = some [(.owned (exitStatusValue 0))]) ∧
      ∃ m', Reaches guardedDivisionCode env.unordered m m' ∧ Final guardedDivisionCode env.unordered m'

end Kernel
