import Fixtures.SafetyControls
import Fixtures.OverlapStates
import Whitefoot.SecondCaseState
import Whitefoot.StateTypesProof

/-!
# The first overlap case with a postcondition

`store` ensures that its slot holds the value it is given. Its two calls write
`left` and `right`, and may overlap [PAR-1]. This file gives the program, its
code, its symbolic code and the execution that overlaps the calls, for
`Fixtures/OverlapFacts.lean`.
-/

namespace Kernel.OverlapFacts

/-- The first overlap case with a postcondition on `store`. -/
def storedLines : List String :=
  overlapCaseLines.flatMap fun l =>
    if l == "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {" then
      ["fn store(slot: &u64, value: u64) -> result: unit writes(slot) contract {", "  ensures slot^ == value;", "} {"]
    else [l]

/-- The items of its derivation tree, as a literal. -/
def storedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes storedLines))

/-- The program as the judgments and the rows read it. -/
def storedSource : Source := readSource (.node "program" (CTree.toTreeList storedItems))

/-- The first overlap case's parameters, with no release of a call statement's
result: `store` returns `unit`, whose release does no work [EXEC-6]. A site's
members have no row for one, and the symbolic code reads the statements' edges
from the same parameters. -/
def params : RowParams := { overlapCaseParams with discarded := fun _ _ => none }

def storedBase : SourceCodeK := { source := storedSource, params }

/-- Its code with the site of its two calls. -/
def storedCode : SiteCode := ⟨storedBase, overlapCaseSites⟩

/-- The second whole program's setting, with the row of `store`. -/
def setting : StateSetting :=
  { secondCaseStateSetting with
    rowPaths := fun _ _ => []
    rowWrites := fun fn => if fn == "store" then [("slot", secondCaseWhole)] else [] }

instance : DecidableEq setting.Ty := inferInstanceAs (DecidableEq secondCaseStateSetting.Ty)

/-- What the symbolic code reads of the program, as the second whole
program's reads it. -/
def stateParams : SourceStateParams setting where
  entry f := ((secondCaseStateParams storedSource).entry f).map fun s =>
    { fn := s.fn, params := s.params, contract := s.contract, ctx := s.ctx, ranges := s.ranges }
  declared n := (secondCaseDeclared storedSource n).map fun d =>
    { params := d.params, contract := d.contract, resultTy := d.resultTy, ctx := d.ctx }
  litTy := firstCaseLitTy
  exprTy := secondCaseExprTy params storedSource
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

def sym : SrcCode setting := srcCode params stateParams storedSource

def derives : State setting → Obligation → Bool := ObligationProblem.derives

/-- The program's arrivals in an execution, as SAFE-2 reads them. -/
def arrivals (ms : List (Machine SourcePt)) : List (SourcePt × ArrivalAt setting) :=
  arrivalsOf setting ValidityDigest.ofTrace sym.joinOf sym.preds sym.opens referentBinding (fromStart ms)

/-- Whether the recorded state of an arrival's point covers it. -/
def Covered (x : SourcePt × ArrivalAt setting) : Prop :=
  ∃ st, stateAt sym derives (SPt.of x.1) = some st ∧ Covers setting st x.2

/-- The execution that overlaps the two calls, up to their launch, newest
machine first. -/
def overlapped : List (Machine SourcePt) :=
  OverlapStatesProbe.machines storedCode overlapTaken 40 [Machine.start storedCode]

/-- The point of the second call. -/
def secondPoint : SPt := { fn := "main", pos := [3] }

/-- The entry of the second call, as a member of the site. -/
def atSecond (p : SourcePt) : Bool := decide (SPt.of p = secondPoint) && p.caller.isSome

/-- Whether `left` holds an integer at an arrival. -/
def leftHolds (z : Int) (a : ArrivalAt setting) : Bool :=
  match (a.place (binderName "left" [0])).bind a.store.get? with
  | some (.owned (.int _ _ x)) => x == z
  | _ => false

/-- The integer of the first node named `x`, where that is an integer literal. -/
def literalOf {σ : StateSetting} : List (SNode σ) → String → Option Int
  | [], _ => none
  | n :: ns, x =>
    if x == n.name then
      match n.kind with
      | .val (.lit (.int _ _ k)) => some k
      | _ => none
    else literalOf ns x

/-- Whether a state records, under no condition, that a value read whole from
an ordinary root's version equals the literal `k`. -/
def records (st : State setting) (r : String) (k : Int) : Bool :=
  (st.formal? r).isNone &&
    match st.rootVer r with
    | some ver =>
      st.facts.any fun f => f.plain &&
        match f.stated with
        | .rel (.cmp .eq (.name x) (.name y)) =>
          (st.isVal x && st.readPlain x) && (st.isVal y && st.readPlain y) &&
            (readsWhole st.nodes x ver && literalOf st.nodes y == some k)
        | _ => false
    | none => false

end Kernel.OverlapFacts
