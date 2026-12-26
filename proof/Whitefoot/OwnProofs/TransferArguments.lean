import Whitefoot.Attempts
import Whitefoot.OwnProofs.CallWaits
import Whitefoot.OwnProofs.ExitHoldRow
import Whitefoot.OwnProofs.ExitSeparate
import Whitefoot.OwnProofs.FrameSteps
import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.RowTailSelections

/-!
# A frame's activation, and its argument temporaries at a transfer

The activation of each frame of a strand that goes on exists. A frame at a node
that transfers holds a value in the argument temporary of each parameter of its
function: every edge to such a node leaves a node with a self-tail call
(`transfersFollowTailCalls`), whose row writes a temporary for each argument
[FN-10], and nothing empties one before the frame's next row. A frame that waits
is at no such node, since it waits for a call that comes back to it, and a row of
another strand writes none of its bindings. The fact is an instance of the
induction of `FrameSteps.lean`.
-/

namespace Kernel
namespace TransferArguments

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f g : Frame P} {callers : List (Frame P)} {u v : Store} {es : List RowEvent}
  {ctl : Control P}

/-- Whether node `j` of body `b` transfers. -/
def Transfers (b : Body Ty) (j : Nat) : Prop :=
  ∃ node, b.nodes[j]? = some node ∧ node.transfers = true

/-- The activation of frame `g` exists, and at a node that transfers each
parameter's argument temporary holds a value. -/
def Prepared (R : SeqRun C P Ty) (u : Store) (g : Frame P) : Prop :=
  g.act ∈ u.acts ∧ ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → Transfers b j →
    ∀ i < b.params.length, (u.root? (.binding g.act (tempName "arg" i))).isSome = true

omit [DecidableEq Ty] in
/-- What `transfersFollowTailCalls` says of one body. -/
theorem follows {prog : OwnProgram Ty} (form : transfersFollowTailCalls prog = true) {fn : Nat} {b : Body Ty}
    (body : prog[fn]? = some b) :
    ¬ Transfers b 0 ∧ ∀ (j : Nat) (node : Node Ty) (k : Nat), b.nodes[j]? = some node →
      (node.succ.contains k || node.back == some k) = true → Transfers b k →
        node.evs.any Ev.isTailCall = true ∧ tailCallEnds node.evs = true := by
  have here := List.all_eq_true.mp form b (List.mem_of_getElem? body)
  obtain ⟨entry, edges⟩ := Bool.and_eq_true_iff.mp here
  constructor
  · rintro ⟨node, at_, moves⟩
    rw [at_] at entry
    simp only [Option.all_some, Bool.not_eq_true'] at entry
    exact Bool.noConfusion (entry.symm.trans moves)
  · rintro j node k at_ edge ⟨next, atNext, moves⟩
    have all := List.all_eq_true.mp edges node (List.mem_of_getElem? at_)
    have mem : k ∈ node.succ ++ node.back.toList := by
      rcases Bool.or_eq_true_iff.mp edge with succ | back
      · exact List.mem_append_left _ (List.contains_iff_mem.mp succ)
      · rw [beq_iff_eq.mp back]
        exact List.mem_append_right _ (List.mem_singleton_self k)
    have one := List.all_eq_true.mp all k mem
    rw [atNext] at one
    simp only [Option.all_some, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at one
    exact one.resolve_left fun none_ => Bool.noConfusion (none_.symm.trans moves)

omit [DecidableEq Ty] in
/-- The first self-tail call of a node, and only scope exits after it. -/
theorem split {node : Node Ty} (ends : tailCallEnds node.evs = true) (tail : node.evs.any Ev.isTailCall = true) :
    ∃ pre callee args ws dest post, node.evs = pre ++ .call callee args ws dest true :: post ∧
      ∀ e ∈ post, e.isScopeExit = true := by
  obtain ⟨e, mem, call⟩ := List.any_eq_true.mp tail
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  rw [eq] at ends
  have after := (RowTail.tail_split call pre ends).2
  cases e <;> try contradiction
  rename_i callee args ws dest again
  cases again
  · contradiction
  · exact ⟨pre, callee, args, ws, dest, post, eq, after⟩

/-- The row of a node with an edge to one that transfers leaves the argument
temporaries there. -/
private theorem landed (form : transfersFollowTailCalls R.prog = true) (reach : R.Reached m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl) {fn j : Nat} {b : Body Ty}
    {node : Node Ty} (rf : Hold.RowFacts R f u ctl fn j b node) (alive : f.act ∈ u.acts) {n : P}
    (edge : Strands.EdgeTo R.nodeOf fn node n) : Prepared R u { f with point := n } := by
  refine ⟨alive, fun fn' k b' pt hb moves i lt => ?_⟩
  obtain ⟨k', at_, edge⟩ := edge
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans pt))
  obtain rfl : b = b' := Option.some.inj (rf.body.symm.trans hb)
  obtain ⟨tail, ends⟩ := (follows form rf.body).2 j node _ rf.hn edge moves
  obtain ⟨pre, callee, args, ws, dest, post, events, exits⟩ := split ends tail
  have typed := (callsTyped_at reach.1.2.2.2.1 rf.body (List.mem_of_getElem? rf.hn)
    (e := .call callee args ws dest true) (by rw [events]; simp)).1
  have count : args.length = b.params.length := by
    simp only [evTyped] at typed
    split at typed
    · rename_i cb hcb
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨listed, same⟩, _⟩ := typed
      rw [same, rf.body] at hcb
      obtain rfl := Option.some.inj hcb
      simp only [argsTyped, Bool.and_eq_true, beq_iff_eq] at listed
      exact listed.1
    · cases typed
  exact Occupancy.present_after_tail reach run res rf.point rf.body rf.hn events exits (by rw [count]; exact lt)

omit [Code C P] [DecidableEq Ty] in
/-- A row begins and ends no activation. -/
theorem row_acts {r : StrandReach} {row : Row P} {initial final : Store} {evs : List RowEvent} {ctl : Control P}
    (ok : execRow r row initial [] = .ok final evs ctl) : final.acts = initial.acts := by
  refine execRow_induction r row initial final evs ctl ok (fun s _ => s.acts = initial.acts) rfl ?_
  intro _ _ _ _ _ _ _ _ step _ ih
  exact (RowFormedStep.advance_acts step).trans ih

/-- A caller waits at no node that transfers. -/
private theorem caller_plain (frames : R.ReachableFrames) (form : transfersFollowTailCalls R.prog = true)
    (reach : R.Reached m) (run : R.Running m s st f) (stack : st.frames = f :: callers)
    (mem : g ∈ callers) {fn j : Nat} {b : Body Ty} (point : R.nodeOf g.point = some (fn, j))
    (body : R.prog[fn]? = some b) : ¬ Transfers b j := by
  have all := (frames m reach).2 run.2.1 s st run.2.2.1
  rw [stack] at all
  have waits : ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P),
      R.SuspendedAgree m (f :: callers) holes above rest → g ∈ rest → ∃ over, R.WaitsHeldAt m g over := by
    intro rest
    induction rest with
    | nil => intro _ _ _ h; cases h
    | cons y rest ih =>
      intro holes above agree h
      obtain ⟨_, here, _, below⟩ := agree
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨above, here⟩
      · exact ih _ _ below h
  obtain ⟨above, fn', r, fa, ja, pointG, _, held⟩ := waits callers _ _ all.2 mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans pointG))
  unfold waitsHeld at held
  rw [body] at held
  cases ha : R.prog[fa]? with
  | none => simp [ha] at held
  | some ba =>
    simp only [ha, Bool.and_eq_true] at held
    obtain ⟨k, _, call⟩ := List.any_eq_true.mp held.1.1
    cases hn : b.nodes[k]? with
    | none => simp [hn] at call
    | some node =>
      simp only [hn, Bool.and_eq_true] at call
      obtain ⟨edge, last⟩ := call
      intro moves
      obtain ⟨tail, ends⟩ := (follows form body).2 k node _ hn edge moves
      cases hl : node.evs.getLast? with
      | none => simp [hl] at last
      | some e =>
        rw [hl] at last
        have none_ := no_tail_of_ends (e := e)
          (by cases e <;> first | rfl | (rename_i again; cases again <;> first | rfl | simp at last))
          (by cases e <;> first | rfl | simp at last) ends hl
        exact Bool.noConfusion (none_.symm.trans tail)

/-- A row leaves the bindings of a frame of another strand as they are. -/
private theorem other_root (frames : R.ReachableFrames) (reach : R.Reached m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl) {y : Strand P}
    (mem : y ∈ m.strands) (ne : y.id ≠ st.id) (own : R.order.home g.act.1 = y.id) (x : String) :
    u.root? (.binding g.act x) = m.store.root? (.binding g.act x) := by
  have sid := ExitOthers.strand_id run.2.2.1
  have found : m.strand? y.id = some y :=
    OwnStep.find?_of_nodup (reached_strands reach.1 reach.2.2.1).1 mem
  have here := List.mem_of_find?_eq_some run.2.2.1
  obtain ⟨rest, stack⟩ := run.2.2.2.2.2
  have agree := (frames m reach).2 run.2.1 s st run.2.2.1
  rw [Strand.awaited_run run.2.2.2.2.1, run.2.2.2.1, stack] at agree
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := agree
  rw [← stack] at agrees
  have fid : R.order.home f.act.1 = s :=
    (ExitHistory.frame_ids reach run.2.1 here f (by rw [stack]; exact List.mem_cons_self)).trans sid
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st here).within
  have apart : y.id ≠ s := by rw [← sid]; exact ne
  have outside := ExitSeparate.exit_writes_apart reach run res ⟨fn, j, b, a, point, body, state, agrees⟩ fid
    within apart ((atomicStackHolds C P Ty R m s st reach run.2.1 run.2.2.1).2.2 y.id y apart found)
  exact (ExitSeparate.row_apart res outside).1.root (.binding g.act x) own

/-- The fact as one of the induction over a run. -/
def tracking (frames : R.ReachableFrames) (form : transfersFollowTailCalls R.prog = true) :
    FrameSteps.Tracking R R.facts where
  At u _ _ g _ := Prepared R u g
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep := by
    rintro u t v t' h g rest _ (args | ⟨m, s, st, f, callers, es, ctl, reach, rfl, run, stack, res, side⟩) k
    · exact ⟨(args k.1).1, fun fn j b pt hb moves i lt => (args k.1).2 i (k.2 fn j b pt hb moves i lt)⟩
    · have acts : v.acts = m.store.acts := row_acts res
      refine ⟨by rw [acts]; exact k.1, fun fn j b pt hb moves i lt => ?_⟩
      rcases side with below | ⟨y, mem, ne, own⟩
      · exact (caller_plain frames form reach run stack below pt hb moves).elim
      · rw [other_root frames reach run res mem ne own]
        exact k.2 fn j b pt hb moves i lt
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  move _ _ at_ here k := ⟨k.1, fun fn' j' b' pt hb => k.2 fn' j' b' (at_.trans (here.symm.trans pt)) hb⟩
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by
    refine ⟨List.mem_singleton_self _, fun fn j b pt hb moves => ?_⟩
    have entry : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (entry.symm.trans pt))
    exact ((follows form hb).1 moves).elim
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach run res
    have alive : f.act ∈ u.acts := by rw [row_acts res]; exact input.1
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n → Prepared R u { f with point := n } :=
      fun edge => landed form reach run res rf alive edge
    have edge := rf.edge
    cases ctl
    case goto n =>
      rcases edge.2 with ⟨_, _, _, hn⟩ | next
      · refine ⟨alive, fun fn' j' b' pt hb moves => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hn.symm.trans pt))
        exact ((follows form hb).1 moves).elim
      · exact to next
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case create kind walk value dest n =>
      cases kind
      · exact to edge.2
      all_goals exact edge.elim
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, trivial⟩
    case joinOne => exact ⟨to edge.2, trivial⟩
    case share => exact to edge.2
    case atomicBegin => exact ⟨to edge.1, trivial⟩
    case atomicEnd => exact to edge.1
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    all_goals exact edge.elim
  call {m s st f callers u es entry n args dests N} reach run stack res _ _ hN _ := by
    refine ⟨by rw [hN, PlaceFrame.bind_acts]; exact List.mem_cons_self, fun fn j b pt hb moves => ?_⟩
    obtain ⟨_, _, _, _, rf⟩ := Hold.row_facts reach run res
    obtain ⟨fn', _, at_, _⟩ := rf.call entry args dests n rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans pt))
    exact ((follows form hb).1 moves).elim
  start {m s st f callers u es entry n args dest walk N} reach run stack res _ _ hN _ := by
    refine ⟨by rw [hN, PlaceFrame.bind_acts]; exact List.mem_cons_self, fun fn j b pt hb moves => ?_⟩
    obtain ⟨_, _, _, _, rf⟩ := Hold.row_facts reach run res
    obtain ⟨fn', _, at_, _⟩ := rf.start entry args dest n walk rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans pt))
    exact ((follows form hb).1 moves).elim

/-- The activation of a running frame exists, and at a node that transfers each
parameter's argument temporary holds a value. -/
theorem prepared (frames : R.ReachableFrames) (form : transfersFollowTailCalls R.prog = true)
    (reach : R.Reached m) (run : R.Running m s st f) : Prepared R m.store f := by
  have ready := FrameSteps.ready (tracking frames form) reach run.2.1 (List.mem_of_find?_eq_some run.2.2.1)
  have all := ready.running run.2.2.2.2.1
  obtain ⟨rest, stack⟩ := run.2.2.2.2.2
  rw [stack] at all
  simp only [FrameSteps.Stack] at all
  exact all.1.2.2

end TransferArguments
end Kernel
