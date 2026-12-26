import Fixtures.SafetyControls
import Fixtures.StatementInstances
import Whitefoot.OverlapCase
import Whitefoot.SecondCaseState

/-!
# What a recorded fact says of an overlapped execution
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

def storedSource : Source := readSource (.node "program" (CTree.toTreeList storedItems))

def storedBase : SourceCodeK := { source := storedSource, params := overlapCaseParams }

def storedCode : SiteCode := ⟨storedBase, overlapCaseSites⟩

def setting : StateSetting :=
  { secondCaseStateSetting with
    rowPaths := fun _ _ => []
    rowWrites := fun fn => if fn == "store" then [("slot", secondCaseWhole)] else [] }

def stateParams : SourceStateParams setting where
  entry f := ((secondCaseStateParams storedSource).entry f).map fun s =>
    { fn := s.fn, params := s.params, contract := s.contract, ctx := s.ctx, ranges := s.ranges }
  declared n := (secondCaseDeclared storedSource n).map fun d =>
    { params := d.params, contract := d.contract, resultTy := d.resultTy, ctx := d.ctx }
  litTy := firstCaseLitTy
  exprTy := secondCaseExprTy storedSource
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

def sym : SrcCode setting := srcCode overlapCaseParams stateParams storedSource

def derives : State setting → Obligation → Bool := ObligationProblem.derives

/-- The machines the root context's steps pass through, newest first. -/
def machines (c : SiteCode) (env : Env) : Nat → List (Machine SourcePt) → List (Machine SourcePt)
  | 0, ms => ms
  | n + 1, ms =>
    match ms.head?.bind fun m => stepBy c env m [] with
    | some m => machines c env n (m :: ms)
    | none => ms

def showTerm : Term → String
  | .lit _ _ z => s!"{z}"
  | .name x => s!"`{x}`"
  | .deref t => s!"{showTerm t}^"
  | .entry t => s!"entry {showTerm t}"
  | _ => "?"

def showStated : Stated → String
  | .rel (.cmp op a b) => s!"{showTerm a} {reprStr op} {showTerm b}"
  | _ => "??"

def showKind : NodeKind → String
  | .val .own => "own"
  | .val (.lit (.int _ _ z)) => s!"lit {z}"
  | .val (.read v p) => s!"read {v} at {p.length}"
  | .val (.handed _) => "handed"
  | .val (.refRead ..) => "refRead"
  | .val (.ref _) => "ref"
  | .val _ => "val"
  | .ver .base => "base"
  | .ver (.value x) => s!"value {x}"
  | .ver (.write o p .effect) => s!"write {o} {p.length} effect"
  | .ver (.write o p _) => s!"write {o} {p.length}"
  | .ver (.region a b _ _) => s!"region {a} {b}"
  | .ver _ => "ver"

#eval show IO Unit from do
  let ms := machines storedCode overlapTaken 200 [Machine.start storedCode]
  let mut out : List String := [s!"{ms.length} machines, sites {(sitesOf overlapCaseParams storedSource) == overlapCaseSites}"]
  for (x, a) in readyArrivals setting (fun _ => ()) sym.joinOf sym.preds sym.opens referentBinding (fromStart ms) do
    out := out ++ [s!"{x.fn} {x.pos} {x.phase} {x.caller.isSome}: left {((a.place (binderName "left" [0])).bind a.store.get?).isSome}, state {(stateAt sym derives (SPt.of x)).isSome}"]
  match stateAt sym derives (SPt.of { fn := "main", pos := [3], phase := 0 }) with
  | none => out := out ++ ["no state"]
  | some st =>
    out := out ++ st.roots.map (fun r => s!"root {r.1} -> {r.2}") ++ st.nodes.map (fun n => s!"node {n.name}: {showKind n.kind}") ++
      st.facts.map (fun f => s!"fact {f.id} plain {f.plain}: {showStated f.stated}") ++ st.known.map (s!"known {·.1}")
  throw (IO.userError ("\n".intercalate out))

theorem sites_derived : sitesOf overlapCaseParams storedSource = overlapCaseSites := by decide +kernel

theorem state_known : (stateAt sym derives (SPt.of { fn := "main", pos := [3], phase := 0 })).isSome = true := by
  decide +kernel

theorem launched : ((machines storedCode overlapTaken 40 [Machine.start storedCode]).head?.map (·.members.length)) = some 2 := by
  decide +kernel

end Kernel.OverlapFacts
