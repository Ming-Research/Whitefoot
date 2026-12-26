import Whitefoot.OwnProofs.Strands

/-!
# What a realized control says of the edge it takes (#1584)

`controlMatches` checks that a control goes on at a successor of its node
(`next`), that the node's last event is the event the control belongs to, and
(for a goto) that the events end no step. This file reads what the frame
invariant for atomic statements needs from it: the control's continuation is
an edge of the node's own function (`EdgeTo`), and the node's last event
neither begins nor ends a statement unless the control is the begin's or the
end's (`LastPlain`). A self transfer goes to the first node of the function.
-/

namespace Kernel
namespace Strands

variable {Ty : Type} [DecidableEq Ty] {P : Type}

/-- Point `n` is a node of function `fn` that an edge of `node` reaches. -/
def EdgeTo (nodeOf : P → Option (Nat × Nat)) (fn : Nat) (node : Node Ty) (n : P) : Prop :=
  ∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true

/-- The last event of a node neither begins nor ends an atomic statement. -/
def LastPlain (node : Node Ty) : Prop :=
  (∀ x h g, node.evs.getLast? ≠ some (Ev.atomicBegin x h g)) ∧
    ∀ x, node.evs.getLast? ≠ some (Ev.atomicEnd x)

omit [DecidableEq Ty] in
theorem LastPlain.of_eq {node : Node Ty} {e : Option (Ev Ty)} (hl : node.evs.getLast? = e)
    (hb : ∀ x h g, e ≠ some (Ev.atomicBegin x h g)) (he : ∀ x, e ≠ some (Ev.atomicEnd x)) :
    LastPlain node :=
  ⟨fun x h g h' => hb x h g (hl ▸ h'), fun x h' => he x (hl ▸ h')⟩

omit [DecidableEq Ty] in
theorem LastPlain.of_goesOn {node : Node Ty}
    (h : (node.evs.getLast?.all Ev.goesOn) = true) : LastPlain node := by
  refine ⟨fun x hh g h' => ?_, fun x h' => ?_⟩
  · rw [h'] at h
    simp [Ev.goesOn, Ev.endsStep] at h
  · rw [h'] at h
    simp [Ev.goesOn, Ev.endsStep] at h

/-- The event calls, updates through or starts function `f`. -/
def entersFn (f : Nat) : Ev Ty → Prop
  | .call g _ _ _ _ => g = f
  | .update _ g _ _ => g = f
  | .start g _ _ => g = f
  | _ => False

/-- What a control `controlMatches` admits says of the edge it takes. -/
def ControlEdge (nodeOf : P → Option (Nat × Nat)) (fn : Nat) (node : Node Ty) : Control P → Prop
  | .goto n => LastPlain node ∧
    ((∃ f k, node.evs.getLast? = some (Ev.transfer f k) ∧ nodeOf n = some (fn, 0)) ∨
      EdgeTo nodeOf fn node n)
  | .scopeExit _ _ n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .call entry _ _ resume => LastPlain node ∧
    (∃ f e, node.evs.getLast? = some e ∧ entersFn f e ∧ nodeOf entry = some (f, 0)) ∧
    EdgeTo nodeOf fn node resume
  | .ret _ => LastPlain node ∧ ∃ s r, node.evs.getLast? = some (Ev.ret s r)
  | .create _ _ _ _ n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .start entry _ _ n _ => LastPlain node ∧
    (∃ f e, node.evs.getLast? = some e ∧ entersFn f e ∧ nodeOf entry = some (f, 0)) ∧
    EdgeTo nodeOf fn node n
  | .join n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .joinOne _ n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .share _ _ n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .close _ _ n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .atomicBegin _ _ n => EdgeTo nodeOf fn node n ∧ ∃ x h gd, node.evs.getLast? = some (Ev.atomicBegin x h gd)
  | .atomicEnd n => EdgeTo nodeOf fn node n ∧ ∃ x, node.evs.getLast? = some (Ev.atomicEnd x)
  | .input _ n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .host _ _ _ _ _ n => LastPlain node ∧ EdgeTo nodeOf fn node n
  | .endExecution .. => LastPlain node
  | _ => False

omit [DecidableEq Ty] in
theorem edgeTo_of_next {nodeOf : P → Option (Nat × Nat)} {fn : Nat} {node : Node Ty} {n : P}
    {f' k : Nat} (hn : nodeOf n = some (f', k)) (h1 : f' = fn)
    (h2 : (node.succ.contains k || node.back == some k) = true) :
    EdgeTo nodeOf fn node n := by
  subst h1
  exact ⟨k, hn, h2⟩

theorem controlMatches_edge {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {cx : Ctx Ty} {fn : Nat} {val : Valuation} {st0 : AState Ty} {node : Node Ty}
    {store : Store} {act : ActId} {ctl : Control P}
    (hnd : cx.body.nodes[cx.node]? = some node)
    (typed : ∀ f k, node.evs.getLast? = some (.transfer f k) → f = fn)
    (h : controlMatches cx fn prog nodeOf val st0 node.evs store act ctl = true) :
    ControlEdge nodeOf fn node ctl := by
  have h0 := h
  unfold controlMatches at h
  generalize nodeReleases cx st0 node.evs = r at h
  obtain ⟨rels, ends⟩ := r
  simp only [hnd, Option.map_some, Option.getD_some] at h
  cases ctl
  case input dest n =>
    obtain ⟨_, _, hl, _, next⟩ := controlMatches_input h0
    exact ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'), next.at_node hnd⟩
  case host name args waits dest writes n =>
    obtain ⟨next, last⟩ := controlMatches_host h0
    refine ⟨?_, next.at_node hnd⟩
    rcases last with ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩
    all_goals exact LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h')
  case close handle dest n =>
    obtain ⟨_, _, hl, _, _, next⟩ := controlMatches_close h0
    exact ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'), next.at_node hnd⟩
  case endExecution name args status dest =>
    obtain ⟨_, _, _, _, hl, _⟩ := controlMatches_end h0
    exact LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h')
  case goto n =>
    show LastPlain node ∧
      ((∃ f k, node.evs.getLast? = some (Ev.transfer f k) ∧ nodeOf n = some (fn, 0)) ∨
        EdgeTo nodeOf fn node n)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none =>
      simp only [hl] at h2
      replace h2 := (Bool.and_eq_true_iff.mp h2).2
      rcases hn : nodeOf n with _ | ⟨f', k⟩
      · simp [hn] at h2
      · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'),
          .inr (edgeTo_of_next hn h2.1 h2.2)⟩
    | some e =>
      cases e
      case transfer f k =>
        simp only [hl, beq_iff_eq] at h2
        exact ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'),
          .inl ⟨f, k, rfl, by rw [h2, typed f k hl]⟩⟩
      case atomicBegin x hp gd => simp [hl, Ev.goesOn, Ev.endsStep] at h2
      case atomicEnd x => simp [hl, Ev.goesOn, Ev.endsStep] at h2
      all_goals
        simp only [hl] at h2
        replace h2 := (Bool.and_eq_true_iff.mp h2).2
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h2
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h2
          exact ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'),
            .inr (edgeTo_of_next hn h2.1 h2.2)⟩
  case scopeExit es rs n =>
    show LastPlain node ∧ EdgeTo nodeOf fn node n
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨_, _, hgo⟩, h3⟩ := h
    refine ⟨LastPlain.of_goesOn hgo, ?_⟩
    rcases hn : nodeOf n with _ | ⟨f', k⟩
    · simp [hn] at h3
    · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
      exact edgeTo_of_next hn h3.1 h3.2
  case call entry args dests resume =>
    show LastPlain node ∧ (∃ f e, node.evs.getLast? = some e ∧ entersFn f e ∧ nodeOf entry = some (f, 0)) ∧
      EdgeTo nodeOf fn node resume
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case call f a w d tail =>
        cases tail
        · simp only [hl, Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨⟨⟨he, _⟩, _⟩, h3⟩ := h2
          refine ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'),
            ⟨f, _, rfl, rfl, he⟩, ?_⟩
          rcases hn : nodeOf resume with _ | ⟨f', k⟩
          · simp [hn] at h3
          · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
            exact edgeTo_of_next hn h3.1 h3.2
        · simp [hl] at h2
      case update p f a w =>
        simp only [hl, Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨⟨⟨he, _⟩, h3⟩, _⟩ := h2
        refine ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'),
          ⟨f, _, rfl, rfl, he⟩, ?_⟩
        rcases hn : nodeOf resume with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact edgeTo_of_next hn h3.1 h3.2
      all_goals simp [hl] at h2
  case ret r =>
    show LastPlain node ∧ ∃ s r, node.evs.getLast? = some (Ev.ret s r)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case ret s r' =>
        exact ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'), s, r', rfl⟩
      all_goals simp [hl] at h2
  case create kind w v dest n =>
    show LastPlain node ∧ EdgeTo nodeOf fn node n
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case share x src t =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        refine ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'), ?_⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact edgeTo_of_next hn h3.1 h3.2
      all_goals simp [hl] at h2
  case start entry args dest n _ =>
    show LastPlain node ∧ (∃ f e, node.evs.getLast? = some e ∧ entersFn f e ∧ nodeOf entry = some (f, 0)) ∧
      EdgeTo nodeOf fn node n
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case start f a d =>
        simp only [hl, Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨⟨⟨he, _⟩, _⟩, h3⟩ := h2
        refine ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'),
          ⟨f, _, rfl, rfl, he⟩, ?_⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact edgeTo_of_next hn h3.1 h3.2
      all_goals simp [hl] at h2
  case join n =>
    show LastPlain node ∧ EdgeTo nodeOf fn node n
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case join =>
        simp only [hl] at h2
        refine ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'), ?_⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h2
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h2
          exact edgeTo_of_next hn h2.1 h2.2
      all_goals simp [hl] at h2
  case joinOne dest n =>
    show LastPlain node ∧ EdgeTo nodeOf fn node n
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case joinOne x =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        refine ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'), ?_⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact edgeTo_of_next hn h3.1 h3.2
      all_goals simp [hl] at h2
  case share o dest n =>
    show LastPlain node ∧ EdgeTo nodeOf fn node n
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case handle x hp =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        refine ⟨LastPlain.of_eq hl (fun _ _ _ h' => by cases h') (fun _ h' => by cases h'), ?_⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact edgeTo_of_next hn h3.1 h3.2
      all_goals simp [hl] at h2
  case atomicBegin o hd n =>
    show EdgeTo nodeOf fn node n ∧ ∃ x h gd, node.evs.getLast? = some (Ev.atomicBegin x h gd)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case atomicBegin x hp gd =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        refine ⟨?_, x, hp, gd, rfl⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact edgeTo_of_next hn h3.1 h3.2
      all_goals simp [hl] at h2
  case atomicEnd n =>
    show EdgeTo nodeOf fn node n ∧ ∃ x, node.evs.getLast? = some (Ev.atomicEnd x)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case atomicEnd x =>
        simp only [hl] at h2
        refine ⟨?_, x, rfl⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h2
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h2
          exact edgeTo_of_next hn h2.1 h2.2
      all_goals simp [hl] at h2
  all_goals simp at h

end Strands
end Kernel
