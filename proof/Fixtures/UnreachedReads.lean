import Fixtures.RowActsInstances
import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.CountedRuns
import Whitefoot.SafetyProof
import Whitefoot.SecondCaseBodies

/-!
# A read the row does not reach

A row that stops at a subscript makes none of the reads after it. The acts of
its edge make them all the same, before the act that uses the place. Where such
a read goes through a reference, taking its act asks that the reference be
valid, so `WalkTaken` (`Whitefoot/RowActsStatements.lean`) asks only for the
acts up to the subscript that stops the row, whose bound is judged there
(`judgeSubscripts`). The program here ends `q` before it reads through it:

  let q = &b[0_u64];
  set b = c;
  let x = p^[i][q^];

The row stops at `i` and has not touched `q`. Its acts are taken where `q` is
valid and are not where `q` has ended. Chapter 7 refuses the program [REF-2]
from the read of `q` that its body names. No access the row makes or attempts
shows that read, so a comparison of accesses alone does not find a body that
leaves it out (#1998).
-/

namespace UnreachedReads

open Kernel ArrayLayoutProbe Fixture RowActsInstances

/-! ## The walk and the acts -/

abbrev nested : StateSetting := Subscripts.nested

instance : DecidableEq nested.Ty := inferInstanceAs (DecidableEq RelProbe.T)

def text : String :=
  "fn pick(p: &[Array<u8, 2>], b: Array<u64, 2>, c: Array<u64, 2>, i: u64) -> result: u8 reads(p) {\n" ++
    "  let q = &b[0_u64];\n  set b = c;\n  let x = p^[i][q^];\n  return x;\n}\n"

def source : Option Source :=
  match judgeRecord .source (bytesOf text) with
  | .derived tree _ => some (readSource tree)
  | _ => none

def array : RelProbe.T := .arr RelProbe.u64

def sig : EntrySig nested :=
  { fn := "pick", ranges := [("p", .contiguous)],
    params := [("p", RelProbe.T.ref (.projection (.arr (.int 8 false))), true),
      ("b", array, false), ("c", array, false), ("i", RelProbe.u64, false)],
    contract := { params := ["p", "b", "c", "i"], result := "result", requires := [], ensures := [] }, ctx := {} }

def words (x y : Nat) : Held := .owned (OwnFixture.storage 2 2 0 [some (u64V x), some (u64V y)])

/-- The store as `pick` begins, `p` referring to the two arrays of `table`. -/
def entering (i : Nat) : Store :=
  [("i", Held.owned (u64V i)), ("c", words 0 1), ("b", words 1 0), ("p", Nested.capture)].foldl
      (fun s x => s.setRoot (.binding act x.1) (some x.2)) (Nested.atByte 169)

def start (i : Nat) : ArrivalAt nested :=
  { store := entering i, entry := entering i, history := [base.root, .binding act "p"],
    place := placesAt (entering i) [] act referentBinding, took := fun _ => none }

def valuation (i : Nat) : SValuation :=
  { base := entryBaseOf (entering i) act ["b", "c", "i"] ["p"], own := entryRunOf (entering i) act ["p"],
    took := fun _ => none, place := (start i).place }

/-- The acts of the first two statements, `q` naming the binding's root. -/
def before (q : String) : List (Act nested) :=
  [.lit "zero" (u64V 0) RelProbe.u64, .form "ref" "b" [.index "zero"] (RelProbe.T.ref RelProbe.u64) none,
    .declare "q" q "ref" "q0", .read "new" "c" [], .write "b" [] (.value "new") "b1"]

/-- What the walk of `p^[i][q^]` and its acts come to: whether the state
before it covers the arrival, how the row ends there, how it ends with no `q`
in the store at all, whether its acts are all taken, and whether those up to
the value of `i` are taken and leave the use of the place undefined there, the
rest giving neither `i` nor the reference to the run. -/
structure Walked where
  covered : Bool
  row : String
  without : String
  taken : Bool
  stops : Bool
  deriving BEq, Repr

/-- At `i`, `valid` saying whether `q` is valid when the row begins. -/
def walked (i : Nat) (valid : Bool) : Option Walked := do
  let src ← source
  let f ← src.fn? "pick"
  let s ← stmtAt f.body [2]
  let p ← s.stmt.own.find? fun t => t.prod == "place" && t.tokens.any (·.text == "[")
  let rd : ActReads nested :=
    { names := scopeAt f [2], referent := referentAt f [2], place := referentPlaceAt f [2],
      litTy := fun _ => none, exprTy := fun _ => none }
  let q ← rd.names.lookup "q"
  let entry := stateAtEntry nested sig
  let (a, v) ← StatementInstances.takeActs (valuation i) entry (before q) (start i) (valuation i)
  let history : List Root := [base.root, .binding act "p"] ++ (if valid then [.binding act q] else [])
  let a : ArrivalAt nested := { a with history }
  let st := entry.applyAll (before q)
  let (acts, place) ← placeActs rd "x" 60 p
  let path ← place.paths.find? fun q => match q.base with | .through _ => true | .root _ => false
  let use : Act nested := match path.base with
    | .through ref => .readThrough "used" ref path.path
    | .root r => .read "used" r path.path
  let reached := evaluating (path.namesTo 1) acts
  let row : Row SourcePt := withPlace Fixture.params src act rd.names 60 p fun _ => .outside "found"
  let ends := fun (store : Store) => match execRow {} row store [] with | .stuck why => why | _ => "goes on"
  return {
    covered := StatementInstances.coversB st a v
    row := ends a.store
    without := ends (a.store.setRoot (.binding act q) none)
    taken := (StatementInstances.takeActs v st acts a v).isSome
    stops := reached.length < acts.length &&
      ((StatementInstances.takeActs v st reached a v).any fun (_, w) => pastRun (st.applyAll reached) w use) &&
      (acts.drop reached.length).all fun b => (path.namesTo 1).all fun n => !b.gives n }

-- The row stops at `i`, whatever becomes of `q`, and so do the acts.
#guard walked 5 true ==
  some { covered := true, row := Subscripts.past, without := Subscripts.past, taken := true, stops := true }
#guard walked 5 false ==
  some { covered := true, row := Subscripts.past, without := Subscripts.past, taken := false, stops := true }
#guard ((walked 0 true).map fun w => (w.covered, w.row, w.taken, w.stops)) == some (true, "found", true, false)

/-! ## Validity from chapter 7's judgment

The frame invariant is proved, so what the judgment holds valid on entry to a
node is valid at the machine that runs the node's row. -/

theorem framesAgree : FramesAgree := framesAgree_of_agreeing returnAgrees

theorem valid_of_static {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    (accepts : R.Accepts src) (h : OwnershipPremises w src env) (free : RaceFreeRuns (R.code src) env)
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {fn j : Nat}
    (run : RunningFrame (R.code src) env m s st f) (node : w.nodeOf f.point = some (fn, j))
    {an : Analysis R.BodyTy} (here : (w.realized src env).analysis fn = some an) {r : String}
    (valid : staticValid an j r = true) : refValid m.trace (.binding f.act r) = true :=
  staticValidityIsRefValid_of_framesAgree framesAgree SiteCode SourcePt R.BodyTy (w.realized src env) m st f fn j
    ⟨premises_of_realizes (R := w.realized src env) (codeRealizes accepts h free) (h.holds free) h.constants
      (h.handles free) (h.walks free) (h.starts free) m run.1 (free m run.1), ⟨s, run⟩, node⟩ an r here valid

/-! ## The roots an edge reads, against chapter 7's state at its node -/

/-- The roots the acts read that the state before the edge holds. A formal's
referent is reached through its parameter's binding, which the acts read. -/
def heldReads {σ : StateSetting} (st : State σ) (acts : List (Act σ)) : List String :=
  (acts.filterMap fun
    | .read _ r _ => if (st.rootVer r).isSome && (st.formal? r).isNone then some r else none
    | _ => none).eraseDups

/-- The second whole program's reads that chapter 7 does not hold valid or
live on entry to their node, beside the number of reads compared. -/
def secondCaseReads : Nat × List (Nat × Nat × String) :=
  let all := secondCaseProg.zipIdx.flatMap fun (b, fn) =>
    let an := analyzeBody secondCaseCells (secondCasePr fn) b
    (List.range b.nodes.length).flatMap fun j =>
      ((secondCaseSym.transfers secondCaseDerives).filter fun t => some t.1 == secondCasePointOf (fn, j)).flatMap
        fun (_, st, acts) => ((st.map (heldReads · acts)).getD []).map fun r =>
          let x := SecondCaseBody.localName r
          (fn, j, r, staticValid an j x || ((an.pass.ins[j]?).join.any fun a => a.live.contains x))
  (all.length, all.filterMap fun (fn, j, r, ok) => if ok then none else some (fn, j, r))

#guard secondCaseReads == (18, [])

end UnreachedReads
