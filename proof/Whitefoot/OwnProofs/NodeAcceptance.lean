import Whitefoot.OwnStatements

/-!
# No event of an accepted node is rejected

The pass records each entry state together with the rejections from checking
the node in that state. Later steps can add rejections but cannot remove
them. Within the node each event sees the state left by its prefix.
-/

namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- The event fold of `runPass` threads the state and collects every rejection. -/
def collectOwnEvent (c : Ctx Ty) : AState Ty × List OwnRejection → Ev Ty → AState Ty × List OwnRejection :=
  fun (s, rs) e => let (s', rs') := evStep c s e; (s', rs ++ rs')

/-- Every populated entry of a pass with no rejections gives the state
from which its node's events were checked without rejection. -/
private def EntriesAccepted (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (po : PassOut Ty) : Prop :=
  po.rejections = [] → ∀ {j : Nat} {a : AState Ty} {node : Node Ty},
    po.ins[j]? = some (some a) → b.nodes[j]? = some node →
    (node.evs.foldl (collectOwnEvent (ctxAt tc pr b j)) (a, [])).2 = []

private theorem entries_record {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {po : PassOut Ty} (prev : EntriesAccepted tc pr b po) (i : Nat) (input : AState Ty × List OwnRejection) :
    EntriesAccepted tc pr b (
      let (s, jr) := input
      let node := (b.nodes[i]?).getD {}
      let (out, rs) := node.evs.foldl (collectOwnEvent (ctxAt tc pr b i)) (s, [])
      { ins := po.ins.set i (some s), outs := po.outs.set i (some out),
        rejections := po.rejections ++ jr ++ rs }) := by
  obtain ⟨s, jr⟩ := input
  dsimp only
  generalize he : ((b.nodes[i]?).getD {}).evs.foldl (collectOwnEvent (ctxAt tc pr b i)) (s, []) = result
  obtain ⟨out, rs⟩ := result
  intro h j a node ha hn
  obtain ⟨hprev, hrs⟩ := List.append_eq_nil_iff.mp h
  change (po.ins.set i (some s))[j]? = some (some a) at ha
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp ha
  by_cases hij : i = j
  · subst j
    simp at hget
    subst a
    rw [hn] at he
    exact (congrArg Prod.snd he).trans hrs
  · refine prev (List.append_eq_nil_iff.mp hprev).1 ?_ hn
    exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hlt, by
      simpa [List.getElem_set, hij, Ne.symm hij] using hget⟩

private theorem entries_fold {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {step : PassOut Ty → Nat → PassOut Ty} {initial : PassOut Ty} {indices : List Nat}
    (start : EntriesAccepted tc pr b initial)
    (keep : ∀ po i, EntriesAccepted tc pr b po → EntriesAccepted tc pr b (step po i)) :
    EntriesAccepted tc pr b (indices.foldl step initial) := by
  induction indices generalizing initial with
  | nil => exact start
  | cons i rest ih => exact ih (keep initial i start)

/-- A pass with no rejections checks the events at every recorded entry,
whatever loop summaries it started with. -/
theorem runPass_node_not_rejected {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {extra : List (Nat × List (Holder Ty))} {j : Nat} {a : AState Ty} {node : Node Ty}
    (h : (runPass tc pr b extra).rejections = [])
    (ha : (runPass tc pr b extra).ins[j]? = some (some a)) (hn : b.nodes[j]? = some node) :
    (node.evs.foldl (collectOwnEvent (ctxAt tc pr b j)) (a, [])).2 = [] := by
  have inv : EntriesAccepted tc pr b (runPass tc pr b extra) := by
    unfold runPass
    apply entries_fold
    · intro _ k s n hs _
      have hm := List.mem_of_getElem? hs
      cases (List.mem_replicate.mp hm).2
    · intro po i prev
      exact entries_record prev i _
  exact inv h ha hn

/-- Even when the fuel runs out, the pass returned by `settle` is the pass
at the returned summaries. -/
theorem settle_eq_runPass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (fuel : Nat) (start : List (Nat × List (Holder Ty))) :
    ∃ extra conv, settle tc pr b fuel start = (runPass tc pr b extra, extra, conv) := by
  induction fuel generalizing start with
  | zero => exact ⟨start, false, rfl⟩
  | succ n ih =>
    rw [settle]
    split
    · exact ⟨start, true, rfl⟩
    · exact ih _

/-- Acceptance excludes both pass and backedge rejections in each body. -/
theorem body_not_rejected {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : Program Ty} {fn : Nat} {b : Body Ty} (ha : accepted tc pr prog = true)
    (hb : prog[fn]? = some b) : (analyzeBody tc (pr fn) b).rejections = [] := by
  simp only [accepted, Bool.and_eq_true] at ha
  have hnil : checkOwnership tc pr prog = [] := List.isEmpty_iff.mp ha.1
  have hf := (List.getElem?_eq_some_iff.mp hb).1
  cases hr : (analyzeBody tc (pr fn) b).rejections with
  | nil => rfl
  | cons r rs =>
    have hm : r ∈ checkOwnership tc pr prog := by
      unfold checkOwnership
      exact List.mem_flatMap.mpr ⟨fn, List.mem_range.mpr hf, by simp [hb, hr]⟩
    simp [hnil] at hm

/-- What `nodeAt?` gives: the body, the analysis's state on entry to the node,
the node, and the node's context. -/
theorem nodeAt?_some {tc : TypeCells Ty} {prog : Program Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat}
    {c : Ctx Ty} {st0 : AState Ty} {node : Node Ty} (h : nodeAt? tc prog pr fn j = some (c, st0, node)) :
    ∃ b, prog[fn]? = some b ∧ (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some st0) ∧
      b.nodes[j]? = some node ∧ c = { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } := by
  unfold nodeAt? at h
  cases hb : prog[fn]? with
  | none => simp [hb] at h
  | some b =>
    cases hs : (analyzeBody tc (pr fn) b).pass.ins[j]? with
    | none => simp [hb, hs] at h
    | some o =>
      cases o with
      | none => simp [hb, hs] at h
      | some a =>
        cases hn : b.nodes[j]? with
        | none => simp [hb, hs, hn] at h
        | some nd =>
          simp [hb, hs, hn] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨b, rfl, hs, hn, rfl⟩

/-- In an accepted program the event fold starting at the state returned
by `nodeAt?` produces no rejections. -/
theorem node_not_rejected {tc : TypeCells Ty} {prog : Program Ty} {pr : Nat → Nat → Query Ty → Bool}
    {fn j : Nat} {c : Ctx Ty} {a : AState Ty} {node : Node Ty}
    (ha : accepted tc pr prog = true) (hn : nodeAt? tc prog pr fn j = some (c, a, node)) :
    (node.evs.foldl (collectOwnEvent c) (a, [])).2 = [] := by
  obtain ⟨b, hb, hs, hnode, rfl⟩ := nodeAt?_some hn
  have hr := body_not_rejected ha hb
  obtain ⟨extra, conv, hp⟩ := settle_eq_runPass tc (pr fn) b (summaryFuel b) []
  unfold analyzeBody at hs hr
  rw [hp] at hs hr
  exact runPass_node_not_rejected (tc := tc) (pr := pr fn) (extra := extra)
    (List.append_eq_nil_iff.mp hr).1 hs hnode

private theorem collectOwnEvent_eq (c : Ctx Ty) (acc : AState Ty × List OwnRejection) (e : Ev Ty) :
    collectOwnEvent c acc e = ((evStep c acc.1 e).1, acc.2 ++ (evStep c acc.1 e).2) := by
  obtain ⟨s, rs⟩ := acc
  cases h : evStep c s e
  simp [collectOwnEvent, h]

/-- No suffix can erase a rejection already collected. -/
private theorem before_suffix {c : Ctx Ty} {acc : AState Ty × List OwnRejection} {es : List (Ev Ty)}
    (h : (es.foldl (collectOwnEvent c) acc).2 = []) : acc.2 = [] := by
  induction es generalizing acc with
  | nil => exact h
  | cons e es ih =>
    have he := ih (acc := collectOwnEvent c acc e) h
    rw [collectOwnEvent_eq] at he
    exact (List.append_eq_nil_iff.mp he).1

private theorem prefix_state (c : Ctx Ty) (acc : AState Ty × List OwnRejection) (es : List (Ev Ty)) :
    (es.foldl (collectOwnEvent c) acc).1 = es.foldl (fun s e => (evStep c s e).1) acc.1 := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih, collectOwnEvent_eq, List.foldl_cons]

/-! ## The two states recorded for a node -/

private def Recorded (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (j : Nat) (po : PassOut Ty) : Prop :=
  ∃ a, po.ins[j]? = some (some a) ∧
    po.outs[j]? = some (some (((b.nodes[j]?).getD {}).evs.foldl
      (fun s e => (evStep (ctxAt tc pr b j) s e).1) a))

private theorem record_states {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {j : Nat} {po : PassOut Ty} (hj : j < b.nodes.length) (i : Nat)
    (hi : po.ins.length = b.nodes.length) (ho : po.outs.length = b.nodes.length)
    (input : AState Ty × List OwnRejection) :
    let (s, jr) := input
    let node := (b.nodes[i]?).getD {}
    let (out, rs) := node.evs.foldl (collectOwnEvent (ctxAt tc pr b i)) (s, [])
    let next : PassOut Ty := {
      ins := po.ins.set i (some s), outs := po.outs.set i (some out),
      rejections := po.rejections ++ jr ++ rs }
    next.ins.length = b.nodes.length ∧ next.outs.length = b.nodes.length ∧
      (i = j ∨ Recorded tc pr b j po → Recorded tc pr b j next) := by
  obtain ⟨s, jr⟩ := input
  dsimp only
  generalize he : ((b.nodes[i]?).getD {}).evs.foldl (collectOwnEvent (ctxAt tc pr b i)) (s, []) = result
  obtain ⟨out, rs⟩ := result
  refine ⟨by simpa using hi, by simpa using ho, fun prev => ?_⟩
  by_cases hij : i = j
  · subst i
    have hout := prefix_state (ctxAt tc pr b j) (s, []) ((b.nodes[j]?).getD {}).evs
    rw [he] at hout
    refine ⟨s, List.getElem?_eq_some_iff.mpr ⟨by simp [hi, hj], by simp⟩,
      List.getElem?_eq_some_iff.mpr ⟨by simp [ho, hj], ?_⟩⟩
    simpa using congrArg some hout
  · obtain ⟨a, ha, hz⟩ := prev.resolve_left hij
    obtain ⟨_, ha⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨_, hz⟩ := List.getElem?_eq_some_iff.mp hz
    exact ⟨a, List.getElem?_eq_some_iff.mpr ⟨by simp [hi, hj], by
      simpa [List.getElem_set, hij, Ne.symm hij] using ha⟩,
      List.getElem?_eq_some_iff.mpr ⟨by simp [ho, hj], by
        simpa [List.getElem_set, hij, Ne.symm hij] using hz⟩⟩

private theorem recorded_fold {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {j : Nat} {step : PassOut Ty → Nat → PassOut Ty} {initial : PassOut Ty} {indices : List Nat}
    (hi : initial.ins.length = b.nodes.length) (ho : initial.outs.length = b.nodes.length)
    (hj : j ∈ indices ∨ Recorded tc pr b j initial)
    (keep : ∀ (po : PassOut Ty) i, po.ins.length = b.nodes.length → po.outs.length = b.nodes.length →
      (step po i).ins.length = b.nodes.length ∧ (step po i).outs.length = b.nodes.length ∧
        (i = j ∨ Recorded tc pr b j po → Recorded tc pr b j (step po i))) :
    Recorded tc pr b j (indices.foldl step initial) := by
  induction indices generalizing initial with
  | nil => exact hj.resolve_left (by simp)
  | cons i rest ih =>
    obtain ⟨hi', ho', hrec⟩ := keep initial i hi ho
    apply ih hi' ho'
    rcases hj with hm | prev
    · rcases List.mem_cons.mp hm with he | hm
      · exact .inr (hrec (.inl he.symm))
      · exact .inl hm
    · exact .inr (hrec (.inr prev))

/-- At every node of a body, the analysis has an entry state and records
as output exactly the result of processing the events from that state.
The pass visits every index, even a node with no forward predecessors. -/
theorem analysis_states (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) {b : Body Ty}
    {j : Nat} {node : Node Ty} (hn : b.nodes[j]? = some node) :
    ∃ a, (analyzeBody tc pr b).pass.ins[j]? = some (some a) ∧
      (analyzeBody tc pr b).pass.outs[j]? = some (some (node.evs.foldl
        (fun s e => (evStep (ctxAt tc pr b j) s e).1) a)) := by
  obtain ⟨extra, conv, hp⟩ := settle_pass tc pr b (summaryFuel b) []
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have h : Recorded tc pr b j (runPass tc pr b extra) := by
    unfold runPass
    apply recorded_fold
    · simp
    · simp
    · exact .inl (List.mem_range.mpr hj)
    · intro po i hi ho
      exact record_states hj i hi ho _
  unfold analyzeBody
  rw [hp]
  simpa only [Recorded, hn, Option.getD_some] using h

/-- Each occurrence of an event is checked in the state left by the events
before it, starting at the analysis's entry state for this node. -/
theorem event_not_rejected {tc : TypeCells Ty} {prog : Program Ty} {pr : Nat → Nat → Query Ty → Bool}
    {fn j : Nat} {c : Ctx Ty} {a : AState Ty} {node : Node Ty}
    (ha : accepted tc pr prog = true) (hn : nodeAt? tc prog pr fn j = some (c, a, node))
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (he : node.evs = pre ++ (e :: post)) :
    (evStep c (pre.foldl (fun s x => (evStep c s x).1) a) e).2 = [] := by
  have h := node_not_rejected ha hn
  rw [he, List.foldl_append, List.foldl_cons] at h
  have hr := before_suffix h
  rw [collectOwnEvent_eq, prefix_state] at hr
  exact (List.append_eq_nil_iff.mp hr).2

end Kernel
