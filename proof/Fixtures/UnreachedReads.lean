import Fixtures.RowActsInstances
import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.MemberConclusions
import Whitefoot.SecondCaseBodies
import Whitefoot.SafetyProof.OwnershipContents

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

The row stops at `i` and has not touched `q`. Without the write of `b` its acts
are taken, `q` being valid, and they are not where the write has ended `q`. Chapter 7 refuses the program [REF-2]
from the read of `q` that its body names. No access the row makes or attempts
shows that read, so a comparison of accesses alone does not find a body that
leaves it out (#1998). The endpoints of a run after a base that stops, and the
second place of an exchange whose first stops, are read by the acts alike.
-/

namespace UnreachedReads

open Kernel ArrayLayoutProbe Fixture RowActsInstances

/-! ## The walk and the acts -/

abbrev nested : StateSetting := Subscripts.nested

instance : DecidableEq nested.Ty := inferInstanceAs (DecidableEq RelProbe.T)

/-- `pick` with `stmt` after `q` is formed and, where `ended`, its target
written. -/
def textOf (ended : Bool) (stmt : String) : String :=
  "fn pick(p: &[Array<u8, 2>], b: Array<u64, 2>, c: Array<u64, 2>, i: u64) -> result: u8 reads(p) {\n" ++
    "  let q = &b[0_u64];\n" ++ (if ended then "  set b = c;\n" else "") ++ "  " ++ stmt ++ "\n  return 0_u8;\n}\n"

def sourceOf (ended : Bool) (stmt : String) : Option Source :=
  match judgeRecord .source (bytesOf (textOf ended stmt)) with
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

/-- The acts of the statements before `stmt`, `q` naming the binding's root. -/
def before (ended : Bool) (q : String) : List (Act nested) :=
  [.lit "zero" (u64V 0) RelProbe.u64, .form "ref" "b" [.index "zero"] (RelProbe.T.ref RelProbe.u64) none,
    .declare "q" q "ref" "q0"] ++
  if ended then [.read "new" "c" [], .write "b" [] (.value "new") "b1"] else []

/-- The references valid after an act of these: `q` from its binding to the
write of the array it refers into [REF-2]. -/
def validAfter (q : String) : StatementInstances.HistoryOf nested
  | .declare _ root .., _, _, valid => List.append valid [.binding act root]
  | .write "b" .., _, _, valid => List.filter (fun r => !decide (r = .binding act q)) valid
  | _, _, _, valid => valid

/-- What a walk and its acts come to: whether the state before it covers the
arrival, how the row ends there, how it ends with no `q` in the store at all,
whether an act is undefined at a subscript whose base and offset the acts just
before it, one at least, do not give (`UndefinedBefore`), those up to them being
taken, and whether every act before the undefined one is taken, or every act
where none is. -/
structure Walked where
  covered : Bool
  row : String
  without : String
  stops : Bool
  taken : Bool
  deriving BEq, Repr

/-- A walk of the statement `stmt`: its acts, the act that uses its place the
last, and its row. -/
abbrev Walk := Source → ActReads nested → Tree → Option (List (Act nested) × Row SourcePt)

/-- Whether the acts `done` end in ones that give neither the base nor the
offset by which `act` is undefined, those up to the last that gives one of
them being taken. -/
def stopsBefore (st : State nested) (a : ArrivalAt nested) (v : SValuation) (done : List (Act nested))
    (act : Act nested) : Bool :=
  act.place?.any fun path =>
    let reached := evaluating (path.namesTo 1) done
    !reached.isEmpty && reached.length < done.length &&
      ((StatementInstances.takeActs v st reached a v).any fun (_, w) => pastRun (st.applyAll reached) w act) &&
      (done.drop reached.length).all fun b => (path.namesTo 1).all fun n => !b.gives n

/-- The state before `stmt` with the arrival there. -/
def third (i : Nat) (ended : Bool) (q : String) : Option (State nested × ArrivalAt nested × SValuation) :=
  let entry := stateAtEntry nested sig
  (StatementInstances.takeActsWith (validAfter q) (valuation i) entry (before ended q) (start i) (valuation i)).map
    fun (a, v) => (entry.applyAll (before ended q), a, v)

/-- The statement `stmt` with what its acts read and the binding `q`. -/
def reading (ended : Bool) (stmt : String) : Option (Source × ActReads nested × Tree × String) := do
  let src ← sourceOf ended stmt
  let pos := [if ended then 2 else 1]
  let f ← src.fn? "pick"
  let s ← stmtAt f.body pos
  let rd : ActReads nested :=
    { names := scopeAt f pos, referent := referentAt f pos, place := referentPlaceAt f pos,
      litTy := fun v => match v with | .int 64 false _ => some RelProbe.u64 | _ => some (.int 8 false)
      exprTy := fun e => match e.kids with
        | [.node "atom" [.node "borrow_expr" _]] => some (RelProbe.T.ref (.projection (.int 8 false)))
        | _ => some (.arr (.int 8 false)) }
  return (src, rd, s, ← rd.names.lookup "q")

/-- The walk of the statement `stmt` at `i`, `valid` saying whether `q` is valid
when its row begins. -/
def walked (stmt : String) (walk : Walk) (i : Nat) (valid : Bool) : Option Walked := do
  let (src, rd, s, q) ← reading (!valid) stmt
  let (st, a, v) ← third i (!valid) q
  let (acts, row) ← walk src rd s
  let site := (acts.zipIdx.find? fun (b, n) => stopsBefore st a v (acts.take n) b).map (·.2)
  let ends := fun (store : Store) => match execRow {} row store [] with | .stuck why => why | _ => "goes on"
  return {
    covered := StatementInstances.coversB st a v
    row := ends a.store
    without := ends (a.store.setRoot (.binding act q) none)
    stops := site.isSome
    taken := (StatementInstances.takeActs v st (acts.take (site.getD acts.length)) a v).isSome }

/-- The first place a statement writes that ends as `ends` says. -/
def placeIn (s : Tree) (ends : Tree → Bool) : Option Tree :=
  s.stmt.own.find? fun t => t.prod == "place" && ends t

/-- The place `p^[i][q^]`, read. -/
def element : Walk := fun src rd s => do
  let p ← placeIn s fun t => t.tokens.any (·.text == "[")
  let (acts, place) ← placeActs rd "x" 60 p
  let path ← place.paths.find? fun q => match q.base with | .through _ => true | .root _ => false
  let use : Act nested := match path.base with
    | .through ref => .readThrough "used" ref path.path
    | .root r => .read "used" r path.path
  return (acts ++ [use], withPlace Fixture.params src act rd.names 60 p fun _ => .outside "found")

/-- The run `&p^[i][0_u64..q^]`, formed. -/
def run : Walk := fun src rd s => do
  let p ← placeIn s fun t => (runBorrow? t).isSome
  let run ← runBorrow? p
  let (acts, _) ← runActs rd "x" 60 run (borrowOf p)
  return (acts, withRunOf Fixture.params src act rd.names 60 run fun _ => .outside "found")

/-- The exchange of `p^[i][1_u64]` and `p^[0_u64][q^]`. -/
def swapped : Walk := fun src rd s => do
  let call ← s.stmt.own.find? (·.prod == "call")
  let (p, q) ← exchangedPlaces call.kids
  let (acts, _) ← exchangeActs rd 60 "x" p q
  return (acts, withExpr Fixture.params src act rd.names 60 (.node "expr" [call]) fun _ => .outside "found")

def elementText : String := "let x = p^[i][q^];"
def runText : String := "let x = &p^[i][0_u64..q^];"
def swapText : String := "swap(first: &p^[i][1_u64], second: &p^[0_u64][q^]);"

/-- What each walk comes to where `i` is past the run. -/
def stopped (taken : Bool) : Option Walked :=
  some { covered := true, row := Subscripts.past, without := Subscripts.past, stops := true, taken }

-- The row stops at `i`, whatever becomes of `q`, and so do the acts. Those
-- after `i` are taken too only where `q` is valid.
#guard walked elementText element 5 true == stopped true
#guard walked elementText element 5 false == stopped false
#guard walked runText run 5 true == stopped true
#guard walked runText run 5 false == stopped false
#guard walked swapText swapped 5 true == stopped true
#guard walked swapText swapped 5 false == stopped false

-- With `i` in the run no walk stops there, and the element is found.
#guard ((walked elementText element 0 true).map fun w => (w.covered, w.row, w.stops)) == some (true, "found", false)
#guard ((walked runText run 0 true).map fun w => (w.covered, w.row == Subscripts.past, w.stops)) == some (true, false, false)
#guard ((walked swapText swapped 0 true).map fun w => (w.covered, w.row == Subscripts.past, w.stops)) == some (true, false, false)

/-! ## Where a bound is judged -/

/-- How many times the bound of `i` in `p^[i][q^]` is refused, under a
derivation that answers only in a state that has a value for the offset of `i`
and none for the one after it: judged after the acts `done` of the edge, the
state before them being the one after the rest. -/
def refusedWith (done : List (Act nested) → List (Act nested)) : Option Nat := do
  let (_, rd, s, q) ← reading false elementText
  let (st, _, _) ← third 0 false q
  let p ← placeIn s fun t => t.tokens.any (·.text == "[")
  let (acts, place) ← placeActs rd "x" 60 p
  let path ← place.paths.head?
  let [.index i, .index j] := path.path | none
  let derives := fun (st : State nested) (_ : Obligation) => (st.tyOf (st.canon i)).isSome && (st.tyOf (st.canon j)).isNone
  let after := done acts
  let earlier := st.applyAll (acts.take (acts.length - after.length))
  return (judgeSubscripts derives earlier after { path with path := [.index i] }).length

-- The bound is asked where `i` has its value and the later offset has none.
#guard refusedWith id == some 0
-- Asked in the state after every act, as it was before #1998, it is refused.
#guard refusedWith (fun _ => []) == some 1

/-! ## Validity from chapter 7's judgment

The frame invariant is proved, so what the judgment holds valid on entry to a
node is valid at the machine that runs the node's row, up to the first taken
launch. -/

theorem valid_of_static {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (real : RealizesProgram (R.started src start received) env (R.cells src) (R.answers src)
      (R.bodies src) w.nodeOf w.ownVal)
    (answers : ProvesHolds (R.started src start received) env (R.cells src) (R.answers src) w.nodeOf w.ownVal)
    (h : OwnershipPremises w src env start received)
    (frozen : FrozenValuesFit (w.realized src env start received))
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {fn j : Nat}
    (run : OrderedFrame (R.started src start received) env m s st f) (node : w.nodeOf f.point = some (fn, j))
    {an : Analysis R.BodyTy} (here : (w.realized src env start received).analysis fn = some an) {r : String}
    (valid : staticValid an j r = true) : refValid m.trace (.binding f.readAct r) = true :=
  staticValidityIsRefValid (Started SiteCode) SourcePt R.BodyTy
    (w.realized src env start received) m st f fn j
    ⟨premises_of_realizes (R := w.realized src env start received) real answers h.constants
      (h.handles free) (h.quiet free) (h.walks free) (h.starts free) h.waits
      (InOrder.stateContentsFit_of_realizes (R := w.realized src env start received) real answers h.constants
        (h.handles free) (h.quiet free) (h.walks free) (h.starts free) h.waits frozen (h.types free) h.literals) frozen
      (h.types free) h.literals m ⟨run.1.1, run.2⟩ (free m run.1.1), ⟨s, run.1⟩, node⟩ an r here valid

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
          (fn, j, r, staticValid an j r || ((an.pass.ins[j]?).join.any fun a => a.live.contains r))
  (all.length, all.filterMap fun (fn, j, r, ok) => if ok then none else some (fn, j, r))

#guard secondCaseReads == (18, [])

end UnreachedReads

namespace UnreachedReads

open Kernel ArrayLayoutProbe RowActsInstances

/-- The first borrow completes without an access, even when the array
is missing. The rest of this same call stops in its first subscript.
These are row inputs, with no claim of reachability. -/
def borrowBeforeStop (remove : Bool) : Option (Bool × String) := do
  let (src, rd, s, q) ← reading false "f(a: &c[0_u64], b: p^[i][q^]);"
  let (_, a, _) ← third 5 false q
  let call ← s.stmt.own.find? (·.prod == "call")
  let [(some x, first), (some y, second)] := callArgs call.kids | none
  let p := Place.binding act (← rd.names.lookup "c")
  let store := if remove then a.store.setRoot p.root none else a.store
  let one : Row SourcePt := withAtom Fixture.params src act rd.names 60 first fun h =>
    .finish (.endExecution "" [] h)
  let .ok mid [] (.endExecution _ _ (.ref target _)) := execRow {} one store [] | none
  guard (target == p.below (Layout.slotPath 0))
  let both : Row SourcePt := withArgs Fixture.params src act rd.names 60 [(x, first), (y, second)]
    fun _ => .outside "finished"
  let .stuck why := execRow {} both store [] | none
  return (mid.placeExists target, why)

#guard borrowBeforeStop false == some (true, Subscripts.past)
#guard borrowBeforeStop true == some (false, Subscripts.past)

/-! ## A held key

The first row of a part move holds the operands the second one cannot read
again. A borrow among them is formed in the second row, so the direct borrow
held here is the key of `&b[key]`. -/

/-- Whether each operand the first row holds is a direct borrow. -/
def heldBorrow (stmt : String) : Option (List Bool) := do
  let (_, rd, s, _) ← reading false stmt
  let move ← partMove? rd.names s.stmt
  return move.held.map fun x => (borrowedOutright (atomExpr x.2)).isSome

#guard heldBorrow "f(a: move c[0_u64], b: &b[1_u64], d: p^[i][q^]);" == some [false, false]
#guard heldBorrow "f(a: move c[0_u64], b: &b[&c[1_u64]], d: p^[i][q^]);" == some [false, true, false]

/-- Whether the place of the held `key` exists where the row writes it, `c`
being two arrays of which the first is already taken, and how the row ends. -/
def heldBeforeStop (key : String) : Option (Bool × String) := do
  let (src, rd, s, q) ← reading false s!"f(a: move c[0_u64], b: &b[{key}], d: p^[i][q^]);"
  let (_, a, _) ← third 5 false q
  let move ← partMove? rd.names s.stmt
  let [first, (x, offset), last] := move.held | none
  let inner := OwnFixture.storage 2 2 0 [some (u64V 0), some (u64V 1)]
  let c := Place.binding act (← rd.names.lookup "c")
  let store := a.store.setRoot c.root (some (.owned (OwnFixture.storage 2 2 0 [some inner, some inner])))
  let holds := fun (held : List (String × Tree)) (next : Row SourcePt) => holdAll Fixture.params src act rd.names 60 [] held next
  let one := holds [first] (withAtom Fixture.params src act rd.names 60 offset fun h =>
    .finish (.endExecution "" [] h))
  let .ok mid _ (.endExecution _ _ (.ref target _)) := execRow {} one store [] | none
  let .stuck why := execRow {} (holds [first, (x, offset), last] (.outside "finished")) store [] | none
  return (mid.placeExists target, why)

-- The later operand stops both rows at its subscript. The place below the
-- part already taken is gone when the row writes the reference.
#guard heldBeforeStop "&c[1_u64][0_u64]" == some (true, Subscripts.past)
#guard heldBeforeStop "&c[0_u64][0_u64]" == some (false, Subscripts.past)

end UnreachedReads
