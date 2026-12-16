import Whitefoot.SecondCaseBodies
import Whitefoot.StateAcceptance
import Whitefoot.OwnStatements

/-!
# The second whole program's statements

The statements the three readings of the second whole program
(`SecondCase.lean`) are to meet, each a row of `theorems.txt`, proved by the
items that follow this one: its bytes derive its tree; it is accepted, part
L4's judgment answered by part L8's states and part L8's states deriving the
requirement at its call; without the requirement it is refused; the rows'
code runs safely to status 0, every arrival covered by its states; and the
ownership conclusions part L4's statements give at its subscripts, its live
bindings and its valid references, for any code that realizes its
transcription and whose frames its states cover.

No code meets `SecondCaseOwnership`'s realization and coverage premises
together until parts L4 and L7/L8 lay an array's elements out alike: part
L4's storage keeps them under its slots part, beside the descriptor words
[WIN-1], where parts L7 and L8, and the construct table's rows, select an
element as a part of the value
(`research/investigations/places-and-progress/SECOND-CASE.md`).
-/

namespace Kernel

/-- The program's bytes derive one tree, `secondCaseTree`, by the syntactic
stages of chapter 3 [GRAM-1, GRAM-2]. -/
def SecondCaseParses : Prop :=
  ∃ toks, judgeRecord .source secondCaseBytes = .derived secondCaseTree toks

/-- The program is accepted as far as the model judges it: its bytes derive
its tree, the tree has no delivery GIVE-1 refuses, chapter 12's judgments
give no rejection, part L4's judgment of its transcription accepts it with
part L8's states answering its questions [OWN-7, OP-4], and part L8's state
at its call derives `fill`'s requirement [REL-6]. -/
def SecondCaseAccepted : Prop :=
  SecondCaseParses ∧ giveFailures secondCaseTree = [] ∧
    sourceRejections secondCaseParams secondCaseSource secondCaseTyping = [] ∧
    accepted secondCaseCells secondCasePr secondCaseProg = true ∧
    callRejections secondCaseSym secondCaseDerives = []

/-- Without `fill`'s requirement, part L8's states do not derive the bound of
`fill`'s subscript, so part L4's judgment refuses the transcription [OP-4]. -/
def SecondCaseRequirementNeeded : Prop :=
  accepted secondCaseCells (secondCasePrIn secondCaseUnboundStates) secondCaseProg = false

/-- No execution of the rows' code, in any order of its inputs, has a stuck
strand or a race [SAFE-1, SAFE-3]. -/
def SecondCaseSafe : Prop :=
  ∀ env, SafeRuns secondCaseCode env

/-- Every execution of the rows' code that reaches a machine at which no
source steps, and that the host did not end by terminating it, has ended
there with status 0 [EXEC-8]. -/
def SecondCaseEnds : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches secondCaseCode env.unordered (Machine.start secondCaseCode) m →
      Final secondCaseCode env.unordered m → m.endedByHost = false →
        m.ended = some (.owned (exitStatusValue 0))

/-- Every ready strand of every execution of the rows' code is covered by the
state part L8 derives at its point [STATE-1]. -/
def SecondCaseCovered : Prop :=
  ∀ env, CoveredRuns secondCaseStateSetting secondCaseSym secondCaseCode env secondCaseDerives (fun _ => ())
    secondCaseSym.joinOf secondCaseSym.preds referentBinding SPt.of

/-- A code's realized run of the program's transcription, with part L8's
answers. -/
def secondCaseRealized {C P : Type} (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Realized C P String :=
  { code := c, env, tc := secondCaseCells, pr := secondCasePr, prog := secondCaseProg, nodeOf, val }

/-- For any code that realizes the program's transcription under part L8's
answers, whose running frames its states cover with the questions'
obligations agreeing with the questions, with the one derivation sound: at
every machine an execution reaches with no race, each subscript a node's
first event forms selects places that hold values [OP-4, WIN-1], each
binding the judgment holds live holds a value [OWN-1], and each reference
the judgment holds valid names a place that exists [REF-2]. It follows from
part L4's named statements and `ProvesHoldsOfCover`, its premises. -/
def SecondCaseOwnership : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation),
    NoHoleObserved → ConsumedNotReused → ValidReferenceExists → ProvesHoldsOfCover →
    DerivationSound secondCaseStateSetting.toRelSetting (stateDerivation secondCaseStateSetting secondCaseDerives) →
    RealizesProgram c env secondCaseCells secondCasePr secondCaseProg nodeOf val →
    QueryAgrees secondCaseStateSetting c env secondCaseCells secondCaseProg secondCaseStateAt nodeOf val →
    ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
      Reaches c env (Machine.start c) m → m.record = true → ¬ Race m.trace →
      RunningFrame c env m s st f → nodeOf f.point = some (fn, j) →
      (∀ (b : Body String) (nd : Node String), secondCaseProg[fn]? = some b → b.nodes[j]? = some nd →
        ∀ e ∈ nd.evs.head?.toList, ∀ p ∈ e.places, ∀ (base : RPlace String) (t : String) (i : Sym),
          p = base.extend [.index t i] → boundedIn (secondCasePr fn j) p = true →
          variantsProved (secondCasePr fn j) p = true → stepsTyped secondCaseCells b p = true →
          namesPart p = false →
          ∀ sel, resolvePlace secondCaseCells b (val m f) m.store f.act p = some sel →
            ∀ q ∈ sel.places, m.store.holds q = true) ∧
      (∀ (a : AState String) (x : String), (secondCaseRealized c env nodeOf val).stateAt fn j = some a →
        x ∈ a.live → m.store.holds (Place.binding f.act x) = true) ∧
      (∀ (an : Analysis String) (r : String), (secondCaseRealized c env nodeOf val).analysis fn = some an →
        staticValid an j r = true → ∀ q ∈ heldTargets m.store (.binding f.act r), m.store.placeExists q = true)

end Kernel
