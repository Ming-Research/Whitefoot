import Fixtures.CancellationBesideTesting
import Whitefoot.Walk

/-! Temporary (W2125): the rows a run of the readiness case takes. -/

namespace Probe2125
open Kernel Kernel.Prelude FirstCaseCorners Fixture CallForms CancellationBesideTesting

def env : Env := answering [(([], 0), statusV 0)]
def linked : Option Linked := link (readiness) bools supplied env (typed := besideCancellations)

def ptT : CallPoint SourcePt → String
  | .source p => s!"{p.fn}{p.pos}.{p.phase}"
  | .enter i => s!"enter{i}"
  | .resume i => s!"resume{i}"
def rootT : Root → String
  | .binding a x => s!"{x}@{a.2}"
  | .state o => s!"state{o.2}"
  | _ => "other"
def plT (p : Place) : String := rootT p.root ++ (if p.path.isEmpty then "" else s!"{p.path}")
partial def ownedT : Owned → String
  | .int b s v => s!"(int {b} {s} {v})"
  | .unit => "unit"
  | .handle o => s!"(handle {o.2})"
  | .agg h t ps => s!"(agg {h} {t} {partsT ps})"
  | _ => "other"
where partsT : Parts → String
  | .nil => ""
  | .full v ps => ownedT v ++ "," ++ partsT ps
  | .vacant ps => "_," ++ partsT ps
def heldT : Held → String
  | .owned v => ownedT v
  | .ref q _ => "&" ++ plT q
  | _ => "range"
def ctlT : Control (CallPoint SourcePt) → String
  | .goto n => s!"goto {ptT n}"
  | .call e args ds r => s!"call {ptT e} {args.map fun (x, h) => (x, heldT h)} -> {ds.map plT} resume {ptT r}"
  | .ret rs => s!"ret {rs.map fun v => heldT (.owned v)}"
  | .tail .. => "tail"
  | .start e args d n w => s!"start {ptT e} {args.map fun (x, h) => (x, heldT h)} -> {d.map plT} next {ptT n} walk {w.isSome}"
  | .join n => s!"join {ptT n}"
  | .joinOne d n => s!"joinOne {plT d} {ptT n}"
  | .scopeExit es rel n => s!"exit {es} rel {rel.map fun (p, _) => plT p} next {ptT n}"
  | .create _ _ v d n => s!"create {heldT (.owned v)} -> {plT d} next {ptT n}"
  | .share o d n => s!"share {o.2} -> {plT d} next {ptT n}"
  | .atomicBegin o h n => s!"begin {o.2} beside {h.beside.map (·.2)} ro {h.readOnly} next {ptT n}"
  | .atomicEnd n => s!"end next {ptT n}"
  | .host f args w d ws n => s!"host {f} {args.map fun v => heldT (.owned v)} waits {w} -> {plT d} writes {ws.map plT} next {ptT n}"
  | _ => "other control"
def accT (a : Access) : String :=
  (match a.kind with | .read => "r " | .write => "w " | .consume => "c ") ++ plT a.place

def lines (c : LinkedCode SourcePt) (m : Machine (CallPoint SourcePt)) : List String :=
  m.strands.filterMap fun st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => some (s!"{st.id} {ptT f.point} act{f.act.2}: " ++
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok _ evs ctl => ", ".intercalate ((RowEvent.accesses evs).map accT) ++ " => " ++ ctlT ctl
        | .stuck w => "stuck " ++ w)
    | _, _, _ => none

partial def collect (c : LinkedCode SourcePt) (m : Machine (CallPoint SourcePt)) (seen : List String) : List String :=
  let seen := (lines c m).foldl (fun s l => if s.contains l then s else s ++ [l]) seen
  match m.strands.findSome? fun st => stepBy c env m st.id with
  | some m' => if m'.ended.isSome then seen else collect c m' seen
  | none =>
    match (nextMachines c env m).find? fun m' => m'.ended.isNone with
    | some m' => collect c m' seen
    | none => seen

/-- The machines of the tree of every interleaving, at most `most`, and its depth. -/
partial def count (c : LinkedCode SourcePt) (e : Env) (most : Nat) : List (Machine (CallPoint SourcePt) × Nat) → Nat → Nat → Nat × Nat
  | [], n, d => (n, d)
  | (m, k) :: rest, n, d =>
    if n ≥ most then (n, d) else count c e most ((nextMachines c e m).map (·, k + 1) ++ rest) (n + 1) (max d k)

-- The build fails here and names what it found.
#eval show IO Unit from do
  let some l := linked | throw (IO.userError "no link")
  let env0 := count l.code env 300000 [(Machine.start l.code, 0)] 0 0
  let env1 := count l.code env.unordered 300000 [(Machine.start l.code, 0)] 0 0
  let some l2 := link namedTwice [("shared_new", [.int 8 false], [])] (fired 3) (answering [(([], 0), statusV 3)])
    (typed := besideCancellations) | throw (IO.userError "no second link")
  throw (IO.userError ("\n".intercalate (collect l.code (Machine.start l.code) [] ++
    [s!"definitions {l.code.definitions.map (·.fn.name)}", s!"tree {env0}, unordered {env1}"] ++ ["--- named twice"] ++
    collect l2.code (Machine.start l2.code) [] ++ [s!"definitions {l2.code.definitions.map (·.fn.name)}"])))

end Probe2125
