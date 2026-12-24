import Fixtures.RowsAgainstRealization
import Whitefoot.WalkRealizes

/-!
# Probe for #1942: corrected rows of the first case against the realization

`Repaired` is `firstCaseCode` with the rows that differ from the realization
written as the plan would have the construct table write them. The probe
walks every interleaving natively and reports each machine whose step does
not realize its node, the machines and the longest execution, for a return
that reads its held value and for one that consumes it.
-/

namespace OwnFixture
namespace RepairedProbe

open Kernel

def lowerM : String := binderName "#lower" [1]
def upperM : String := binderName "#upper" [1]
def retM : String := binderName "#ret" [2]
def retW : String := binderName "#ret" [1]

def m (pos : List Nat) (phase : Nat := 0) : SourcePt := FirstCaseProbe.sp "main" pos phase
def w (pos : List Nat) (phase : Nat := 0) : SourcePt := FirstCaseProbe.sp "wait_until_set" pos phase

/-- Each scope exit lists one scope for each binding, the last declared first. -/
def singles (xs : List String) : List (List String) := xs.map fun x => [x]

def heldRet (r : String) (consumes : Bool) : Ev T :=
  .ret (some (.leaf (.use (B r) (if consumes then .move else .bare)))) none

def mainBody (consumes : Bool) : Body T :=
  { locals := [(cellM, "Shared", .own), (lowerM, "u64", .own), (upperM, "u64", .own), (indexM, "u64", .own),
      (handleM, "Shared", .own), (pendingM, "unit", .own), (valueM, "u64", .ref), (retM, "Status", .own)],
    result := some "Status",
    nodes := [
      nd [.share cellM (.leaf (lit (u 0))) "u64"] [1],
      nd [.init lowerM (.leaf (lit (u 0))), .init upperM (.leaf (lit (u 1))),
        .init indexM (.leaf (bare (B lowerM)))] [2],
      nd [.read (B indexM), .branch (B upperM)] [3, 11] none (some indexM),
      nd [.handle handleM (B cellM)] [4],
      nd [.start 1 [mv (B handleM)] (some pendingM)] [5],
      nd [.atomicBegin valueM (B cellM) []] [6],
      nd [.assign (via valueM) (.leaf (lit (u 1))), .scopeExit []] [7],
      nd [.atomicEnd valueM] [8],
      nd [.scopeExit [[valueM]]] [9],
      nd [.joinOne pendingM] [10],
      nd [.scopeExit (singles [pendingM, handleM])] [13],
      nd [.scopeExit (singles [indexM, upperM, lowerM])] [12],
      nd [.init retM (.leaf (lit (status 0))), .scopeExit [[cellM]]] [14],
      nd [.assign (B indexM) (.op "u64" [bare (B indexM)]), .scopeExit []] [] (some 2),
      nd [heldRet retM consumes] []] }

def waitBody (consumes : Bool) : Body T :=
  { params := [("cell", "Shared", .own)], locals := [(valueW, "u64", .ref), (retW, "unit", .own)],
    result := some "unit",
    nodes := [
      nd [.atomicBegin valueW (B "cell") [via valueW]] [1],
      nd [.assign (via valueW) (.leaf (lit (u 2))), .scopeExit []] [2],
      nd [.atomicEnd valueW] [3],
      nd [.scopeExit [[valueW]]] [4],
      nd [.init retW (.leaf (lit .unit)), .scopeExit [["cell"]]] [5],
      nd [heldRet retW consumes] []] }

def prog (consumes : Bool) : OwnProgram T := [mainBody consumes, waitBody consumes]

def nodes : List (SourcePt × (Nat × Nat)) :=
  [(m [0], (0, 0)), (m [1], (0, 1)), (m [1] 2, (0, 2)), (m [1, 0, 0], (0, 3)), (m [1, 0, 1], (0, 4)),
   (m [1, 0, 2], (0, 5)), (m [1, 0, 2, 0, 0], (0, 6)), (m [1, 0, 2] 7, (0, 7)), (m [1, 0, 2] 8, (0, 8)),
   (m [1, 0, 1] 5, (0, 9)), (m [1, 0, 1] 6, (0, 10)), (m [1] 5, (0, 11)), (m [2], (0, 12)), (m [1] 3, (0, 13)),
   (m [2] 4, (0, 14)), (w [0], (1, 0)), (w [0, 0, 0], (1, 1)), (w [0] 7, (1, 2)), (w [0] 8, (1, 3)),
   (w [1], (1, 4)), (w [1] 4, (1, 5))]

def nodeOf (p : SourcePt) : Option (Nat × Nat) := (nodes.find? (·.1 == p)).map (·.2)

/-- The code, with the way a return takes its held value and with or without
the release an assignment makes. -/
structure Repaired where
  consumes : Bool
  displaces : Bool := true

def walkOf (t : T) : Owned → List ObjId := releaseWalk cells t

/-- An assignment of `v` over the live place `q`: the old value goes to the
node's temporary, which the step's scope exit releases. -/
def store (c : Repaired) (act : ActId) (q : Place) (v : Held) (next : SourcePt) : Row SourcePt :=
  let old := Place.binding act (tempName "old" 0)
  if c.displaces then
    .read q fun o => .write old o (.write q v (.finish (.scopeExit [] [(old, walkOf "u64")] next)))
  else .write q v (.finish (.goto next))

/-- Set the state the reference `r` names. -/
def setThrough (c : Repaired) (act : ActId) (r : String) (v : Nat) (next : SourcePt) : Row SourcePt :=
  .read (Place.binding act r) fun h =>
    match h with
    | .ref q _ => store c act q (.owned (u v)) next
    | _ => .outside "no reference"

def exitOf (act : ActId) (ends : List String) (rel : List (String × T)) (next : SourcePt) : Row SourcePt :=
  .finish (.scopeExit (ends.map (Root.binding act)) (rel.map fun (x, t) => (Place.binding act x, walkOf t)) next)

def takeRet (c : Repaired) (act : ActId) (r : String) : Row SourcePt :=
  let k : Held → Row SourcePt := fun h =>
    match h with
    | .owned v => .finish (.ret [v])
    | _ => .outside "a reference returned"
  if c.consumes then .consume (Place.binding act r) k else .read (Place.binding act r) k

def rowOf (c : Repaired) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  let b := Place.binding act
  if pt == m [0] then .finish (.create .shared (walkOf "u64") (u 0) (b cellM) (m [1]))
  else if pt == m [1] then
    .write (b lowerM) (.owned (u 0)) (.write (b upperM) (.owned (u 1))
      (.read (b lowerM) fun h => .write (b indexM) h (.finish (.goto (m [1] 2)))))
  else if pt == m [1] 2 then
    .read (b indexM) fun i => .read (b upperM) fun n =>
      match i, n with
      | .owned (.int _ _ i), .owned (.int _ _ n) =>
        .finish (.goto (if i < n then m [1, 0, 0] else m [1] 5))
      | _, _ => .outside "no integers"
  else if pt == m [1] 5 then
    exitOf act [indexM, upperM, lowerM] [(indexM, "u64"), (upperM, "u64"), (lowerM, "u64")] (m [2])
  else if pt == m [1] 3 then
    .read (b indexM) fun i =>
      match i with
      | .owned (.int _ _ i) => store c act (b indexM) (.owned (.int 64 false (i + 1))) (m [1] 2)
      | _ => .outside "no integer"
  else if pt == m [1, 0, 1] 6 then exitOf act [pendingM, handleM] [(pendingM, "unit")] (m [1] 3)
  else if pt == m [1, 0, 2, 0, 0] then setThrough c act valueM 1 (m [1, 0, 2] 7)
  else if pt == m [2] then
    .write (b retM) (.owned (status 0)) (exitOf act [cellM] [(cellM, "Shared")] (m [2] 4))
  else if pt == m [2] 4 then takeRet c act retM
  else if pt == w [0, 0, 0] then setThrough c act valueW 2 (w [0] 7)
  else if pt == w [1] then
    .write (b retW) (.owned .unit) (exitOf act ["cell"] [("cell", "Shared")] (w [1] 4))
  else if pt == w [1] 4 then takeRet c act retW
  else Code.rowAt firstCaseCode pt act

instance : Code Repaired SourcePt where
  entry _ := Code.entry firstCaseCode
  rowAt := rowOf

def insOf (consumes : Bool) : List (List (Option (AState T))) :=
  (prog consumes).zipIdx.map fun (b, fn) => (analyzeBody cells (noFacts fn) b).pass.ins

/-- The points at which a running frame of `x` does not realize its node. -/
def failing (c : Repaired) (ins : List (List (Option (AState T)))) (x : Machine SourcePt) : List String :=
  if x.ended.isSome then [] else x.strands.flatMap fun st =>
    match st.frames with
    | f :: _ =>
      if strandRealizedB c cells (prog c.consumes) noFacts nodeOf Sym.own (fun fn _ => (ins[fn]?).getD []) x st then []
      else [ptText f.point]
    | [] => []

structure Report where
  machines : Nat := 0
  longest : Nat := 0
  races : Nat := 0
  notEnded : Nat := 0
  bad : List String := []
  deriving Inhabited

/-- Every interleaving, natively. -/
partial def explore (c : Repaired) (ins : List (List (Option (AState T)))) (depth : Nat) (r : Report)
    (x : Machine SourcePt) : Report :=
  let ok := envFree c x && x.record && statementObjectsLiveB x
  let bad := (failing c ins x ++ (if ok then [] else ["machine test"])).filter (!r.bad.contains ·)
  let r := { r with machines := r.machines + 1, longest := max r.longest depth, bad := r.bad ++ bad.eraseDups }
  let nexts := nextMachines c ({} : Env).unordered x
  if nexts.isEmpty then
    { r with races := r.races + (if racesE x.trace.toList then 1 else 0),
             notEnded := r.notEnded + (if x.ended == some (.owned (status 0)) then 0 else 1) }
  else nexts.foldl (explore c ins (depth + 1)) r

def reportOf (c : Repaired) : Report := explore c (insOf c.consumes) 0 {} (Machine.start c)

def Report.text (r : Report) : String :=
  s!"machines {r.machines}, longest {r.longest}, races {r.races}, not ended at 0: {r.notEnded}, failing {r.bad}"

def premises (consumes : Bool) : List (String × Bool) :=
  let p := prog consumes
  [("accepted", accepted cells noFacts p), ("programFormed", programFormed cells noFacts p),
   ("programArgsApart", programArgsApart cells noFacts p), ("callsTyped", callsTyped cells p),
   ("namesFormed", namesFormed p), ("static", staticPremises cells noFacts p),
   ("rebound", noReboundHolders cells noFacts p)]

/-- The machines and longest execution of a code, for the cost. -/
partial def sizeOf {C : Type} [Code C SourcePt] (c : C) (depth : Nat) (r : Nat × Nat) (x : Machine SourcePt) :
    Nat × Nat :=
  (nextMachines c ({} : Env).unordered x).foldl (sizeOf c (depth + 1)) (r.1 + 1, max r.2 depth)

#eval IO.println s!"PROBE table today: {sizeOf firstCaseCode 0 (0, 0) (Machine.start firstCaseCode)}"
#eval IO.println s!"PROBE read return: {premises false}; {(reportOf { consumes := false }).text}"
#eval IO.println s!"PROBE consuming return: {premises true}; {(reportOf { consumes := true }).text}"
#eval IO.println s!"PROBE no displaced release: {(reportOf { consumes := false, displaces := false }).text}"

end RepairedProbe
end OwnFixture
