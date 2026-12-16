import Whitefoot.WalkSafe
import Whitefoot.Realizes

/-!
# A walk that shows a code realizes its program

`RealizesProgram` speaks of every step of every running frame of every
machine an execution reaches. For one code whose executions are finite, the
kernel can walk every interleaving (`walk`, `Walk.lean`) and test at each
machine that each running frame's step realizes its node (`realizedAt`). The
test reads the states on entry to the nodes from a list the caller gives
(`nodeAtIns`), which the kernel checks against the analysis once, so that it
does not analyze a body again at each machine. The decidable premises that judge the program alone are gathered in
`staticPremises`, and `noReboundHolders` is what a valuation that is the same
at every machine needs of the analysis to carry the captured symbols
(`CapturesKept`). `WalkRealizesProofs.lean` turns a true walk and these into
`RealizesProgram` and `RunPremises`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The decidable premises of `RealizesProgram` that judge the program
alone, with `entryTakesNothing`. -/
def staticPremises (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  accepted tc pr prog && programFormed tc pr prog && programArgsApart tc pr prog && callsTyped tc prog &&
    tailArgsFromParams tc pr prog && rowsCover tc pr prog && writesFromRows prog && refArgsApart tc pr prog &&
    namesFormed prog && measuresKept tc pr prog && entryTakesNothing prog

/-- `nodeAt?` with the states on entry to a function's nodes read from
`ins` in place of the analysis: where `ins` gives the analysis's states
(`nodeAtIns_eq`), it is `nodeAt?`, and a walk the kernel follows reads a
literal in place of analyzing a body at each step. -/
def nodeAtIns (tc : TypeCells Ty) (prog : Program Ty) (pr : Nat → Nat → Query Ty → Bool)
    (ins : Nat → Body Ty → List (Option (AState Ty))) (fn j : Nat) : Option (Ctx Ty × AState Ty × Node Ty) :=
  match prog[fn]? with
  | none => none
  | some b =>
    match ((ins fn b)[j]?).bind id, b.nodes[j]? with
    | some st0, some node => some ({ tc, pr := pr fn, body := b, node := j, counted := countedAt b j }, st0, node)
    | _, _ => none

/-- `stepRealizes` with the node and the state on entry to it given: what
`stepRealizes` asks once `nodeAt?` has given them. -/
def stepRealizesAt {P : Type} (at? : Option (Ctx Ty × AState Ty × Node Ty)) (val : Valuation)
    (prog : Program Ty) (nodeOf : P → Option (Nat × Nat)) (fn : Nat) (st : Store) (act : ActId)
    (before : Nat → Option Store) (res : RowResult P) : Bool :=
  match at? with
  | none => false
  | some (c, st0, node) =>
    match res with
    | .ok store evs ctl =>
      stepActs c fn prog nodeOf val st act before st0 node store evs ctl &&
        stepLeaves c prog val st act before st0 node store evs ctl
    | .stuck _ => true

/-- Whether the step of frame `f` of strand `st` realizes the node `nodeOf`
gives its point (`stepRealizes`, with the states on entry read from `ins`)
and, where it joins every strand the frame started, joins none a binding
statement started (`joinsTakeUnboundStarts`), under the valuation `v`. -/
def frameRealizedB (c : C) (tc : TypeCells Ty) (prog : Program Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (st : Strand P) (f : Frame P) : Bool :=
  match nodeOf f.point with
  | some (fn, j) =>
    stepRealizesAt (nodeAtIns tc prog pr ins fn j) v prog nodeOf fn m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) &&
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store [])
  | none => false

/-- Whether strand `st`, where it is about to run the row of its first
frame, realizes that frame's node (`frameRealizedB`). -/
def strandRealizedB (c : C) (tc : TypeCells Ty) (prog : Program Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (st : Strand P) : Bool :=
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ => frameRealizedB c tc prog pr nodeOf v ins m st f
  | _, _, _ => true

/-- Whether every frame of `m` that runs a row (`RunningFrame`) realizes its
node under the valuation `v`, with the states on entry read from `ins`; a
machine whose execution has ended runs none. -/
def realizedAt (c : C) (tc : TypeCells Ty) (prog : Program Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) : Bool :=
  m.ended.isSome || m.strands.all (strandRealizedB c tc prog pr nodeOf v ins m)

/-- Whether no reference variable the analysis holds valid on entry to a
node is one the loop whose head the node is may rebind (`reboundAt`): then a
valuation that is the same at every machine carries the captured symbols
(`CapturesCarried`). -/
def noReboundHolders (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | some b =>
      (List.range (analyzeBody tc (pr fn) b).pass.ins.length).all fun j =>
        match (analyzeBody tc (pr fn) b).pass.ins[j]? with
        | some (some a) => a.holders.all fun g => g.invalid.isSome || !(reboundAt b j).contains g.name
        | _ => true
    | none => true

end Kernel
