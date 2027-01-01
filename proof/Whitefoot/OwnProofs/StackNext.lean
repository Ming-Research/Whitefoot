module

public import Whitefoot.OwnProofs.ExitQueue
public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.RowNext

/-!
# Part L4: a strand's running frame goes on to its next node (#1811)

Many steps end with the running frame of the acting strand at another node of
its function: a jump, a scope exit, a creation, a start, a
share, the end of an atomic statement, and the step of a strand that waited.
`moved` gives the agreement of the strand's stack after such a step, from the
running frame's at the state on entry to the node it reaches, judged under the
valuation the step leaves, and from the waiting frames'. `along` gives it for a
step along an edge, from the running frame's agreement with the state its node
leaves (`edgeKeepsAgreement`).

`before` is where a step of a row starts: the running frame, with the agreement
of its stack.
-/

@[expose] public section


namespace Kernel
namespace StackNext

variable {C P Ty : Type}

/-! ## The strands a frame started are read by no clause -/

theorem suspendedAgree_children [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {frames : List (Frame P)}
    {f : Frame P} {cs : List StrandId} {holes : List Place} {callers : List (Frame P)}
    (h : R.SuspendedAgree m frames holes f callers) :
    R.SuspendedAgree m frames holes { f with children := cs } callers := by
  cases callers with
  | nil => exact h
  | cons g rest => exact h

theorem rootTy_children {R : SeqRun C P Ty} {f : Frame P} {cs : List StrandId} {callers : List (Frame P)} :
    R.rootTy ({ f with children := cs } :: callers) = R.rootTy (f :: callers) := by
  funext s r
  cases r with
  | binding a x =>
    unfold SeqRun.rootTy stackRootTy
    cases ha : f.act == a <;> simp [List.find?, ha]
  | state o =>
    unfold SeqRun.rootTy stackRootTy
    simp [List.findSome?_cons]
  | _ => rfl

variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st X : Strand P} {f : Frame P} {callers : List (Frame P)}

/-- The running frame of a strand that runs a row, and the agreement of the
strand's stack before the step. -/
theorem before (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) :
    R.Running m s st f ∧
      R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
  obtain ⟨_, _, hss⟩ := stepBy_next h.2.2.2.1
  have live := (stepStrand_next_shape hss).1
  refine ⟨⟨⟨h.1.2.2.1, h.1.2.2.1.still h.2.2.2.1 h.2.2.1 hp hm hfr⟩, live, h.2.2.1, hp, hm, callers, hfr⟩, ?_⟩
  have stack := h.2.1.2 live s st h.2.2.1
  rw [Strand.awaited_run hm, hp] at stack
  rw [hfr] at stack ⊢
  exact stack

/-- The stack agrees after a step that leaves the running frame at another
node of its function and the frames below it waiting, but at the places
`holes` a later step of the strand writes. -/
theorem moved (h : R.StepFrom m s st m') (frames : st.frames = f :: callers)
    {n : P} {cs : List StrandId} {holes releasing : List Place} (found : m'.strand? s = some X)
    (now : X.frames = { f with point := n, children := cs } :: callers) {fn j k : Nat} {b : Body Ty}
    (here : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (there : R.nodeOf n = some (fn, k))
    {a : AState Ty} (state : R.stateAt fn k = some a)
    (agree : CapturesCarried R.tc (reboundAt b k) a (R.val m f)
        (R.val m' { f with point := n, children := cs }) m'.store f.act →
      frameAgrees R.lent R.tc (R.val m' { f with point := n, children := cs }) m'.store m'.trace
        (R.rootTy st.frames m'.store) b f.act holes releasing a = true)
    (waits : (R.valuedAt m).SuspendedAgree m' st.frames holes f callers) :
    R.StackAgrees m' holes releasing X.frames := by
  have reach := h.1.2.2.1
  have step := h.2.2.2.2.2.2.2
  have mem : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have carried : CapturesCarried R.tc (reboundAt b k) a (R.val m f)
      (R.val m' { f with point := n, children := cs }) m'.store f.act :=
    (((capturesKept_step m m' s h.carries s s st X f
      { f with point := n, children := cs } reach step h.2.2.1 mem found rfl).1 callers now).resolve_left
        (fun stays => h.goes_on stays.1) fn k b a there body (Realized.ins_of_stateAt body state)).1
  have types : R.rootTy ({ f with point := n, children := cs } :: callers) = R.rootTy st.frames := by
    rw [frames]
    exact (stackRootTy_point (f := { f with children := cs }) here there).trans rootTy_children
  rw [now]
  show R.FrameAgreesAt m' ({ f with point := n, children := cs } :: callers)
      { f with point := n, children := cs } holes releasing ∧
    R.SuspendedAgree m' ({ f with point := n, children := cs } :: callers) holes
      { f with point := n, children := cs } callers
  constructor
  · refine ⟨fn, k, b, a, there, body, state, ?_⟩
    rw [types]
    exact agree carried
  · apply (suspendedAgree_after (R := R) h.carries reach step h.2.2.1 frames found now
      ({ f with point := n, children := cs } :: callers) holes).mp
    have above := (suspendedAgree_point (R := R.valuedAt m) (m := m') (frames := st.frames)
      (f := { f with children := cs }) (n := n)
      (by change R.nodeOf.functionAt n = R.nodeOf.functionAt f.point
          simp only [NodeMap.functionAt, here, there]) holes callers).mpr (suspendedAgree_children waits)
    exact Creation.stack_types (R := R.valuedAt m) (fs := st.frames) types holes
      { f with point := n, children := cs } callers above

/-- The stack agrees after a step along an edge of the running frame's node. -/
theorem along (h : R.StepFrom m s st m') (frames : st.frames = f :: callers)
    {n : P} {cs : List StrandId} {holes releasing : List Place} (found : m'.strand? s = some X)
    (now : X.frames = { f with point := n, children := cs } :: callers) {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {o : AState Ty} (here : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node) (there : R.nodeOf n = some (fn, k))
    (edge : k ∈ node.succ ∨ node.back = some k) (left : R.outAt fn j = some o)
    (agree : frameAgrees R.lent R.tc (R.val m f) m'.store m'.trace (R.rootTy st.frames m'.store) b f.act holes releasing o
      = true)
    (waits : (R.valuedAt m).SuspendedAgree m' st.frames holes f callers) :
    R.StackAgrees m' holes releasing X.frames := by
  have real := h.1.1
  obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 body
  have state := Realized.stateAt_of (R := R) body
    (pass.atNode (ExitHistory.edge_lt (R := R) real.2.1 body atNode edge)).before
  exact moved h frames found now here body there state (fun carried =>
    edgeKeepsAgreement C P Ty R fn j k b node o _ (R.val m f) (R.val m' { f with point := n, children := cs })
      m'.store m'.trace (R.rootTy st.frames m'.store) f.act holes releasing real.1 real.2.1 body atNode edge left state
      carried agree) waits

end StackNext
end Kernel
