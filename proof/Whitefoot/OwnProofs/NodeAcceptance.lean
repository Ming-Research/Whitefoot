module

public import Whitefoot.OwnStatements

/-!
# No event of an accepted node is rejected

The pass records each entry state together with the rejections from checking
the node in that state. Later steps can add rejections but cannot remove
them. Within the node each event sees the state left by its prefix.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- The event fold of `runPass` threads the state and collects every rejection. -/
def collectOwnEvent (c : Ctx Ty) : AState Ty × List OwnRejection → Ev Ty → AState Ty × List OwnRejection :=
  fun (s, rs) e => let (s', rs') := evStep c s e; (s', rs ++ rs')

/-- Every populated entry of a pass with no rejections gives the state
from which its node's events were checked without rejection. -/
def EntriesAccepted (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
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

/-- Acceptance leaves no kind of rejection of any body. -/
private theorem body_clean {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty} (ha : accepted tc pr prog = true)
    (hb : prog[fn]? = some b) :
    (analyzeBody tc (pr fn) b).rejections = [] ∧
      measureRejections tc (pr fn) prog b (analyzeBody tc (pr fn) b).pass = [] ∧
      updateArgumentRejections tc (pr fn) b (analyzeBody tc (pr fn) b).pass = [] ∧
      clauseRejections tc (pr fn) b (analyzeBody tc (pr fn) b).pass = [] ∧
      frozenRejections tc (pr fn) prog b (analyzeBody tc (pr fn) b).pass = [] := by
  simp only [accepted, Bool.and_eq_true] at ha
  have hnil : checkOwnership tc pr prog = [] := List.isEmpty_iff.mp ha.1
  have hf := (List.getElem?_eq_some_iff.mp hb).1
  unfold checkOwnership at hnil
  have one := List.flatMap_eq_nil_iff.mp hnil fn (List.mem_range.mpr hf)
  simp only [hb] at one
  obtain ⟨most, frozen⟩ := List.append_eq_nil_iff.mp one
  obtain ⟨rest, clauses⟩ := List.append_eq_nil_iff.mp most
  obtain ⟨both, later⟩ := List.append_eq_nil_iff.mp rest
  obtain ⟨own, measures⟩ := List.append_eq_nil_iff.mp both
  exact ⟨own, measures, later, clauses, frozen⟩

/-- Acceptance excludes both pass and backedge rejections in each body. -/
theorem body_not_rejected {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty} (ha : accepted tc pr prog = true)
    (hb : prog[fn]? = some b) : (analyzeBody tc (pr fn) b).rejections = [] :=
  (body_clean ha hb).1

/-- A fold that collects what `f` gives of each event, in the state its
predecessors leave, and is empty at the end gave nothing at any event. -/
private theorem collected_nil {R : Type} (c : Ctx Ty) (f : AState Ty → Ev Ty → List R) (evs : List (Ev Ty))
    (acc : List R × AState Ty)
    (h : (evs.foldl (fun (acc : List R × AState Ty) e => (acc.1 ++ f acc.2 e, (evStep c acc.2 e).1)) acc).1 = []) :
    acc.1 = [] ∧ ∀ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)), evs = pre ++ e :: post →
      f (pre.foldl (fun s e => (evStep c s e).1) acc.2) e = [] := by
  induction evs generalizing acc with
  | nil =>
    refine ⟨h, fun pre e post eq => ?_⟩
    cases pre <;> cases eq
  | cons x xs ih =>
    obtain ⟨nil, rest⟩ := ih _ h
    obtain ⟨before, here⟩ := List.append_eq_nil_iff.mp nil
    refine ⟨before, fun pre e post eq => ?_⟩
    cases pre with
    | nil =>
      cases eq
      exact here
    | cons y ys =>
      cases eq
      exact rest ys e post rfl

/-- No event of a reached node of an accepted program writes a place that may
be a descriptor word or lie through one: no assignment's or update's target,
no operand of an exchange, and no reference argument at a parameter the
callee's row writes [TYPE-2]. It is a consequence of the judgment of this
chapter and no premise. -/
theorem measuresUnwritten_of_accepted {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (ha : accepted tc pr prog = true) (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a))
    {pre post : List (Ev Ty)} {e : Ev Ty} (h : node.evs = pre ++ e :: post) :
    writesMeasure prog (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) e = false := by
  have clean := (body_clean ha hb).2.1
  unfold measureRejections at clean
  have lj := (List.getElem?_eq_some_iff.mp hj).1
  have node := List.flatMap_eq_nil_iff.mp clean j (List.mem_range.mpr lj)
  simp only [hi, hj, Option.bind_some, id] at node
  have here := (collected_nil (ctxAt tc (pr fn) b j)
    (fun s e => if writesMeasure prog s e then
      [(ctxAt tc (pr fn) b j).reject "TYPE-2" "a write to or through a measure"] else []) _ _ node).2 pre e post h
  cases w : writesMeasure prog (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) e with
  | false => rfl
  | true => simp [w] at here

/-- No event of a reached node of an accepted program writes a place that may lie
in a frozen object's value [TYPE-2, SHARE-1]. -/
theorem frozenUnwritten_of_accepted {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (ha : accepted tc pr prog = true) (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a))
    {pre post : List (Ev Ty)} {e : Ev Ty} (h : node.evs = pre ++ e :: post) :
    writesFrozen prog (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) e = false := by
  have clean := (body_clean ha hb).2.2.2.2
  unfold frozenRejections at clean
  have lj := (List.getElem?_eq_some_iff.mp hj).1
  have node := List.flatMap_eq_nil_iff.mp clean j (List.mem_range.mpr lj)
  simp only [hi, hj, Option.bind_some, id] at node
  have here := (collected_nil (ctxAt tc (pr fn) b j)
    (fun s e => if writesFrozen prog s e then
      [(ctxAt tc (pr fn) b j).reject "TYPE-2" "a write to or through a frozen object's value"] else []) _ _ node).2
    pre e post h
  cases w : writesFrozen prog (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) e with
  | false => rfl
  | true => simp [w] at here

/-- No in-place update of a reached node of an accepted program has a later
argument that is refused in the state the take of its target leaves
[OP-12, REF-2]. -/
theorem laterArguments_of_accepted {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (ha : accepted tc pr prog = true) (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a))
    {pre post : List (Ev Ty)} {e : Ev Ty} (h : node.evs = pre ++ e :: post) :
    laterArgumentRejections (ctxAt tc (pr fn) b j)
      (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) e = [] := by
  have clean := (body_clean ha hb).2.2.1
  unfold updateArgumentRejections at clean
  have lj := (List.getElem?_eq_some_iff.mp hj).1
  have node := List.flatMap_eq_nil_iff.mp clean j (List.mem_range.mpr lj)
  simp only [hi, hj, Option.bind_some, id] at node
  exact (collected_nil (ctxAt tc (pr fn) b j) (laterArgumentRejections (ctxAt tc (pr fn) b j)) _ _ node).2 pre e post h

/-- What `nodeAt?` gives: the body, the analysis's state on entry to the node,
the node, and the node's context. -/
theorem nodeAt?_some {tc : TypeCells Ty} {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat}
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

/-- In an accepted program no read of a relation judged at a reached node is
of a dead binding or through an invalid reference, in the state the relation
is judged in. -/
theorem clause_not_rejected {tc : TypeCells Ty} {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool}
    {fn j : Nat} {c : Ctx Ty} {a : AState Ty} {node : Node Ty}
    (ha : accepted tc pr prog = true) (hn : nodeAt? tc prog pr fn j = some (c, a, node))
    {r : ClauseRead Ty} (hr : r ∈ node.reads) :
    accessRejection c (clauseState c a node.evs r) r.place = none := by
  obtain ⟨b, hb, hs, hnode, rfl⟩ := nodeAt?_some hn
  have clean := (body_clean ha hb).2.2.2.1
  unfold clauseRejections at clean
  have lj := (List.getElem?_eq_some_iff.mp hnode).1
  have here := List.flatMap_eq_nil_iff.mp clean j (List.mem_range.mpr lj)
  simp only [hs, hnode, Option.bind_some, id] at here
  exact List.filterMap_eq_nil_iff.mp here r hr

/-- Ending scopes makes no reference valid and binds none: one that is valid
after is held, valid and with the same targets, before. -/
theorem scopeExit_holder {c : Ctx Ty} {st : AState Ty} {scopes : List (List String)} {h : Holder Ty}
    (hm : h ∈ (evStep c st (.scopeExit scopes)).1.holders) (valid : h.invalid = none) : h ∈ st.holders := by
  have hm' : h ∈ (st.invalidate c (.scopeEnd scopes.flatten) "its root left scope").holders :=
    (List.mem_filter.mp hm).1
  obtain ⟨g, hg, eq⟩ := List.mem_map.mp hm'
  split at eq
  · subst eq
    cases valid
  · exact eq ▸ hg

/-- A binding live after scopes end was live before. -/
theorem scopeExit_live {c : Ctx Ty} {st : AState Ty} {scopes : List (List String)} {x : String}
    (hm : x ∈ (evStep c st (.scopeExit scopes)).1.live) : x ∈ st.live :=
  (List.mem_filter.mp hm).1

/-- A reference valid where a relation is judged was valid before the scopes
that end before it. -/
theorem clauseState_holder {c : Ctx Ty} {st : AState Ty} {evs : List (Ev Ty)} {r : ClauseRead Ty} {h : Holder Ty}
    (hm : h ∈ (clauseState c st evs r).holders) (valid : h.invalid = none) :
    h ∈ ((evs.take r.after).foldl (fun s e => (evStep c s e).1) st).holders := by
  unfold clauseState at hm
  split at hm
  · exact scopeExit_holder hm valid
  · exact hm

/-- In an accepted program the event fold starting at the state returned
by `nodeAt?` produces no rejections. -/
theorem node_not_rejected {tc : TypeCells Ty} {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool}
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

/-- Each occurrence of an event is checked in the state left by the events
before it, starting at the analysis's entry state for this node. -/
theorem event_not_rejected {tc : TypeCells Ty} {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool}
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
