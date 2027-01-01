module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.ConcurrencyProof.MemberLineage.Invariant
public import Whitefoot.OwnProofs.Aliasing
public import Whitefoot.OwnProofs.MemberConclusions

/-!
# The writes of a call in whose duration members run

The duration of a call is read in the run of an execution in order. The frames
of the caller's strand from the caller down stay as the call left them, and the
frame directly above them reads its own activation (`Under`), so the run's
stack divides there (`stack_split`), and the run stays above the caller where
the execution does (`Ordered.above`). A frame read in the activation of the
callee is then the run's frame directly above the caller, of which
`Aliasing.lean` speaks.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type}

/-! ## The stack read above and below a frame -/

section
variable [PointReading P] (n : NodeMap P Ty)

/-- Above a frame that reads its own activation the stack is read by itself, and
its lowest frame there runs that activation. -/
theorem stack_split {h : Frame P} (here : h.readAct = h.act) (base : List (Frame P)) :
    ∀ above : List (Frame P), ∃ g gs, stack n (above ++ h :: base) = (g :: gs) ++ stack n base ∧
      ((g :: gs).getLast?).map (·.act) = some h.act
  | [] => ⟨own h, [], own_push n h _ here, rfl⟩
  | f :: above => by
    obtain ⟨k, ks, eq, low⟩ := stack_split here base above
    have step : stack n ((f :: above) ++ h :: base) = push n f (k :: (ks ++ stack n base)) := congrArg (push n f) eq
    rw [step, push]
    split
    · rename_i paired
      have same : f.readAct = k.act := by
        simp only [Bool.and_eq_true, beq_iff_eq] at paired
        exact paired.1.1.2
      refine ⟨represent n f k, ks, rfl, ?_⟩
      cases ks with
      | nil =>
        have there : k.act = h.act := Option.some.inj low
        exact congrArg some (same.trans there)
      | cons y ys =>
        rw [List.getLast?_cons_cons] at low ⊢
        exact low
    · refine ⟨own f, k :: ks, rfl, ?_⟩
      rw [List.getLast?_cons_cons]
      exact low

/-- A frame whose activation is not the first of its origin reads its own. -/
theorem Standing.reads_own {n : NodeMap P Ty} {prog : OwnProgram Ty} {s : StrandId} {h : Frame P} {base : List (Frame P)}
    (pos : h.act.2 ≠ 0) : ∀ {above : List (Frame P)}, Standing n prog s (above ++ h :: base) → h.readAct = h.act
  | [], stand => by
    cases stand with
    | own here => exact here
    | member _ _ _ _ zero => exact absurd zero pos
  | _ :: _, stand => Standing.reads_own pos stand.tail

end

/-! ## The frames under a call -/

section
variable [Code C P] {c : C} {env : Env} {a m : Machine P} {s : StrandId} {base : List (Frame P)}

/-- Strand `s` has the frames `base` under others, the lowest of which runs an
activation that is not the first of its origin. -/
def Under (s : StrandId) (base : List (Frame P)) (m : Machine P) : Prop :=
  ∀ st, m.strand? s = some st → ∃ above h, st.frames = above ++ h :: base ∧ h.act.2 ≠ 0

private theorem move_under {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P} {above : List (Frame P)}
    {h : Frame P} (move : CallProof.Move c new fs md gs md') (shape : fs = above ++ h :: base) (pos : h.act.2 ≠ 0)
    (deep : base.length < gs.length) (homes : ∀ g ∈ gs, g.act.1 = g.origin)
    (later : ∀ f ∈ fs, ∀ act, new act → act.1 = f.origin → act.2 ≠ 0) :
    ∃ above' h', gs = above' ++ h' :: base ∧ h'.act.2 ≠ 0 := by
  have moved : ∀ (f f' : Frame P) (rest : List (Frame P)), f :: rest = above ++ h :: base →
      (f'.act.2 ≠ 0 ∨ f'.act = f.act) → ∃ above' h', f' :: rest = above' ++ h' :: base ∧ h'.act.2 ≠ 0 := by
    intro f f' rest eq act
    cases above with
    | nil =>
      rw [List.nil_append] at eq
      obtain ⟨same, tail⟩ := List.cons.inj eq
      refine ⟨[], f', by rw [tail]; rfl, act.elim id fun e => ?_⟩
      rw [e, same]
      exact pos
    | cons y ys =>
      rw [List.cons_append] at eq
      exact ⟨f' :: ys, h, by rw [(List.cons.inj eq).2]; rfl, pos⟩
  cases move with
  | still => exact ⟨above, h, shape, pos⟩
  | leave => exact moved _ _ _ shape (.inr rfl)
  | leaveNone => cases above <;> cases shape
  | next => exact moved _ _ _ shape (.inr rfl)
  | enter => exact moved _ _ _ shape (.inr rfl)
  | @call f fs entry resume args dests act ends opened =>
    obtain ⟨above', h', eq, pos'⟩ := moved f { f with point := resume } fs shape (.inr rfl)
    exact ⟨{ point := entry, act, dests, origin := f.origin } :: above', h', congrArg (List.cons _) eq, pos'⟩
  | @inOrder f fs members cells n gs ends all =>
    obtain ⟨above', h', eq, pos'⟩ := moved f { f with point := n } fs shape (.inr rfl)
    exact ⟨gs ++ above', h', by rw [eq, List.append_assoc], pos'⟩
  | @ret f fs results ends =>
    cases above with
    | nil =>
      rw [List.nil_append] at shape
      rw [(List.cons.inj shape).2] at deep
      exact absurd deep (Nat.lt_irrefl _)
    | cons y ys =>
      rw [List.cons_append] at shape
      exact ⟨ys, h, (List.cons.inj shape).2, pos⟩
  | @tail f fs entry args rel act ends opened =>
    exact moved f _ fs shape
      (.inl (later f List.mem_cons_self act opened (homes _ List.mem_cons_self)))

/-- A step that leaves the strand deeper than `base` keeps those frames. -/
theorem Under.step {src : StepSource} (under : Under s base a) (reach : Reaches c env (Machine.start c) a)
    (step : stepAt c env a src = some m) (some_ : base ≠ [])
    (deep : ∀ st, m.strand? s = some st → base.length < st.frames.length) : Under s base m := by
  intro t found
  have mem := List.mem_of_find?_eq_some found
  have id : t.id = s := by simpa using List.find?_some found
  have after := reach.tail step
  have nd := (distinct_of_reaches reach).strands
  have deep := deep t found
  rcases CallProof.step_moves step t mem with kept | ⟨x, hx, ⟨move, _, same⟩ | ⟨_, f, rest, g, _, one, _⟩⟩
  · exact under t (by rw [← id]; exact strand?_of_nodup nd kept)
  · have before : a.strand? s = some x := by
      rw [← id, same]
      exact strand?_of_nodup nd hx
    obtain ⟨above, h, shape, pos⟩ := under x before
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    refine move_under move shape pos deep (StrandOrigins.homes after _ _ found) fun f hf act new org zero => new.1 ⟨?_, ?_⟩
    · rw [zero]
      exact inv.first _
    · rw [org]
      exact (StrandOrigins.frameOwner reach before hf).used
  · rw [one] at deep
    cases base with
    | nil => exact absurd rfl some_
    | cons =>
      simp only [List.length_cons, List.length_nil] at deep
      omega

end

/-! ## The duration of the call in the run -/

section
variable {Q : Type} {goes some_ : Machine Q → StepSource → Machine Q → Prop} {s : StrandId} {d : Nat} {a b e : Machine Q}

theorem above_append (first : PathAbove goes s d a b) (rest : PathAbove goes s d b e) : PathAbove goes s d a e := by
  induction first with
  | refl => exact rest
  | step _ _ _ src step deep _ ih => exact .step _ _ _ src step deep (ih rest)

theorem above_of (path : StepPath some_ a b)
    (all : ∀ a src b, some_ a src b → goes a src b ∧ ∀ st, b.strand? s = some st → d < st.frames.length) :
    PathAbove goes s d a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step _ ih => exact .step _ _ _ src (all _ _ _ step).1 (all _ _ _ step).2 ih

theorem above_path (path : PathAbove goes s d a b) : StepPath goes a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step _ _ ih => exact .step _ _ _ src step ih

end

variable [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra} {last : Machine P}
  {s : StrandId} {base : List (Frame P)}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)
local notation "S" => inOrder R sizes last

omit [Code C P] [DecidableEq Ty] in
private theorem mapped_strand {u : Machine P} {t : Strand P} (found : u.strand? s = some t) :
    (view u).strand? s = some (mapped t) := by
  unfold project
  rw [lookup, found]
  rfl

theorem Ordered.deep (h : Ordered R sizes last) {u : Machine P} (p : Passed R sizes last u) (under : Under s base u) :
    ∀ t, (view u).strand? s = some t → (stack R.nodeOf base).length < t.frames.length := by
  intro t found
  cases there : u.strand? s with
  | none =>
    unfold project at found
    rw [lookup, there] at found
    cases found
  | some x =>
    obtain rfl := Option.some.inj ((mapped_strand there).symm.trans found)
    obtain ⟨above, k, shape, pos⟩ := under x there
    have stand := (h.stood p x (List.mem_of_find?_eq_some there)).1
    rw [shape] at stand
    obtain ⟨g, gs, eq, _⟩ := stack_split R.nodeOf (Standing.reads_own pos stand) base above
    change _ < (stack R.nodeOf x.frames).length
    rw [shape, eq, List.length_append, List.length_cons]
    omega

/-- Where the execution stays above the frames `base`, so does the run. -/
theorem Ordered.above (h : Ordered R sizes last) {a b : Machine P} (some_ : base ≠ [])
    (path : PathAbove (Timed R.code R.env sizes) s base.length a b) (start : startTo a)
    (finish : Reaches R.code R.env b last) (under : Under s base a) :
    (S).PassesAbove s (stack R.nodeOf base).length (view a) (view b) ∧ Under s base b := by
  induction path with
  | refl => exact ⟨.refl _, under⟩
  | step x y z src timed deep tail ih =>
    have fin : Reaches R.code R.env y last := Lineage.append (originalPath R sizes (above_path tail)) finish
    have reach := originalPath R sizes start
    have after := under.step reach timed.1 some_ deep
    have here := h.deep ⟨start, .step _ _ _ _ timed.1 fin⟩ under
    have there := h.deep ⟨start.tail timed, fin⟩ after
    have turns : Turns R sizes (schedule R sizes last (Piece R sizes last)) x src y :=
      (group_simulation R sizes h.limit h.entry h.rows h.points).lift x src y start timed fin
    obtain ⟨rest, kept⟩ := ih (start.tail timed) finish after
    refine ⟨above_append (above_of turns fun _ _ b' step => ⟨step.2.1, fun t found => ?_⟩) rest, kept⟩
    rcases step.2.2 with rfl | level
    · exact there t found
    · have same := level s
      rw [found] at same
      cases before : (view x).strand? s with
      | none =>
        rw [before] at same
        cases same
      | some t' =>
        rw [before] at same
        rw [show t.frames.length = t'.frames.length from Option.some.inj same]
        exact here t' before

/-- The step of a call is one step of the run. -/
theorem Ordered.calls (h : Ordered R sizes last) {u w : Machine P} {t : Strand P} {g : Frame (Point P)}
    {store : Store} {evs : List RowEvent} {entry resume : Point P} {args : List (String × Held)} {dests : List Place}
    (p : Passed R sizes last u) (timed : Timed R.code R.env sizes u (.strand s) w)
    (finish : Reaches R.code R.env w last) (running : (S).Running (view u) s (mapped t) g)
    (row : (S).result (view u) (mapped t) g = .ok store evs (.call entry args dests resume))
    (moved : view u ≠ view w) : (S).Goes (view u) (.strand s) (view w) := by
  have turns : Turns R sizes (schedule R sizes last (Piece R sizes last)) u (.strand s) w :=
    (group_simulation R sizes h.limit h.entry h.rows h.points).lift u _ w p.start timed finish
  unfold Turns at turns
  generalize from_ : view u = a at turns
  generalize view w = b at turns moved ⊢
  cases turns with
  | refl => exact absurd from_ moved
  | step _ x _ src step _ =>
    subst from_
    obtain ⟨rfl, goes, rfl | level⟩ := step
    · exact goes
    · have ran := SeqRun.At.ran running goes
      obtain ⟨st₁, _, found, _, length, _⟩ := call_machine running row ran
      have same := level s
      have before : (view u).strand? s = some (mapped t) := running.2.2.1
      rw [found, before] at same
      have same : st₁.frames.length = (mapped t).frames.length := Option.some.inj same
      omega

/-- OWN-9 and EFF-5. Each write of the callee outside its activation, a member's
of a group it launched among them, is covered by a declared path selected in
the store and valuation of the original call. -/
theorem callAliasing : CallAliasing := by
  intro C P Ty _ _ _ R m₀ m₁ m s st₀ st g₀ f fn' j' fn j store₀ evs₀ entry resume args dests
    b' node' e callee writes run₀ point₀ row hb' hn' ends called step path runs run placed
    store evs ctl res a ha hw ho
  obtain ⟨given, _, at_⟩ := id runs
  obtain ⟨real, _, ⟨_, limit⟩, _⟩ := id given
  obtain ⟨sizes, start, timed, duration⟩ := timed_call run₀.1 (src := .strand s) step path limit
  have after := start.tail timed
  have h : Ordered R sizes m := ordered_of_read (append_path after (above_path duration)) limit
    (relation_parts real).1 (relation_parts real).2.1
  have finish : Reaches R.code R.env m₁ m := originalPath R sizes (above_path duration)
  have p₀ : Passed R sizes m m₀ := ⟨start, .step _ _ _ _ timed.1 finish⟩
  have p₁ : Passed R sizes m m₁ := ⟨after, finish⟩
  -- the caller
  obtain ⟨rest₀, frames₀⟩ := run₀.2.2.2.2.2
  obtain ⟨k₀, gs₀, there₀, k⟩ := h.view_faces p₀ run₀ frames₀
    (h.speaks_at p₀ run₀ frames₀ (by rw [point₀]; simp))
  have row₀ := k.runs (last := m) row
  -- the frames the call leaves
  obtain ⟨st₁, f₁, found₁, head, length, _, _, act, _⟩ :=
    call_machine (R := R.run) (Realized.run_running.mpr run₀) row step
  obtain ⟨base, frames₁⟩ : ∃ base, st₁.frames = f₁ :: base := by
    cases shape : st₁.frames with
    | nil =>
      rw [shape] at head
      cases head
    | cons x xs =>
      rw [shape] at head
      exact ⟨xs, by rw [Option.some.inj head]⟩
  have size : base.length = st₀.frames.length := by
    rw [frames₁, List.length_cons] at length
    omega
  have some_ : base ≠ [] := by
    intro none_
    rw [none_, frames₀, List.length_cons] at size
    cases size
  have pos : f₁.act.2 ≠ 0 := by
    have first := (FrameStep.inv_reaches run₀.1 (FrameStep.inv_start R.code)).first g₀.origin
    rw [act]
    exact Nat.pos_iff_ne_zero.mp first
  have under : Under s base m₁ := by
    intro x found
    obtain rfl := Option.some.inj (found₁.symm.trans found)
    exact ⟨[], f₁, frames₁, pos⟩
  have stand := (h.stood p₁ st₁ (List.mem_of_find?_eq_some found₁)).1
  rw [frames₁] at stand
  have own₁ : f₁.readAct = f₁.act := Standing.reads_own (above := []) pos stand
  have moved : project (ofExtra sizes) R.nodeOf m₀ ≠ project (ofExtra sizes) R.nodeOf m₁ := by
    intro same
    have back := congrArg (recover (ofExtra sizes)) same
    rw [recover_project, recover_project] at back
    subst back
    obtain rfl := Option.some.inj (run₀.2.2.1.symm.trans found₁)
    omega
  have goes := h.calls p₀ timed finish there₀ row₀ moved
  -- the run's depth under the callee
  obtain ⟨t₁, _, look₁, _, size₁, _⟩ := call_machine there₀ row₀ (SeqRun.At.ran there₀ goes)
  have depth : (stack R.nodeOf base).length = (stack R.nodeOf st₀.frames).length := by
    have same : (project (ofExtra sizes) R.nodeOf m₁).strand? s =
        some (strand Point.own (stack R.nodeOf) (boundary sizes) st₁) := by
      unfold project
      rw [lookup, found₁]
      rfl
    obtain rfl := Option.some.inj (same.symm.trans look₁)
    have size₁ : (stack R.nodeOf st₁.frames).length = (stack R.nodeOf st₀.frames).length + 1 := size₁
    rw [frames₁] at size₁
    change (push R.nodeOf f₁ (stack R.nodeOf base)).length = _ at size₁
    rw [own_push R.nodeOf f₁ _ own₁, List.length_cons] at size₁
    omega
  rw [← size] at duration
  obtain ⟨above, kept⟩ := h.above some_ duration after (.refl _) under
  rw [depth] at above
  -- the callee's step
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  obtain ⟨g, gs, there, l⟩ := h.view_faces h.passed_last run frames
    (h.speaks_at h.passed_last run frames (by rw [at_]; simp))
  have premises := h.premises given
  have shown : (inOrder R sizes m).runs (project (ofExtra sizes) R.nodeOf m)
      (strand Point.own (stack R.nodeOf) (boundary sizes) st) g fn j := ⟨premises, ⟨s, there⟩, l.node.trans at_⟩
  have deep : (stack R.nodeOf st.frames).length = (stack R.nodeOf st₀.frames).length + 1 := by
    obtain ⟨high, x, shape, pos'⟩ := kept st run.2.2.1
    obtain ⟨high', x', low, shape', size', reads⟩ := placed
    obtain ⟨_, eq⟩ := List.append_inj' (shape.symm.trans shape')
      (by rw [List.length_cons, List.length_cons, size, size'])
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    have stand := (h.stood h.passed_last st (List.mem_of_find?_eq_some run.2.2.1)).1
    rw [shape] at stand
    obtain ⟨y, ys, split, bottom⟩ := stack_split R.nodeOf (Standing.reads_own pos' stand) base high
    have whole : stack R.nodeOf st.frames = g :: gs := by rw [frames]; exact l.shape
    rw [← shape, whole, List.cons_append] at split
    obtain ⟨rfl, tail⟩ := List.cons.inj split
    cases ys with
    | nil =>
      rw [whole, tail, List.nil_append, List.length_cons, depth]
    | cons z zs =>
      exfalso
      rw [List.getLast?_cons_cons] at bottom
      obtain ⟨v, isLast, same⟩ := Option.map_eq_some_iff.mp bottom
      have mem : v ∈ gs := by
        rw [tail]
        exact List.mem_append_left _ (List.mem_of_getLast? isLast)
      have order := StackOrder.activationOrder (SeqRun.reached_of_premises premises)
        (List.mem_of_find?_eq_some there.2.2.1)
      change (stack R.nodeOf st.frames).Pairwise _ at order
      rw [whole] at order
      have lt := ((List.pairwise_cons.mp order).1 v mem).2
      rw [same, reads, ← l.act] at lt
      exact Nat.lt_irrefl _ lt
  have all : ∀ (val : Valuation) (act : ActId),
      (inOrder R sizes m).val (project (ofExtra sizes) R.nodeOf m₀) k₀ = val → k₀.act = act →
      ∃ w ∈ writes, ∃ q ∈ selPlaces R.tc val store₀ act w, q.covers a.place = true := by
    rintro _ _ rfl rfl
    exact SeqRun.callAliasing _ _ Ty (inOrder R sizes m) _ _ _ s _ _ k₀ g fn' j' fn j store₀ evs₀ _ _ args dests
      b' node' e callee writes there₀ (k.node.trans point₀) row₀ hb' hn' ends called goes above shown there deep
      store evs _ (l.runs (last := m) res) a ha hw (by rw [l.act]; exact ho)
  exact all _ _ (k.val_eq (last := m)) k.act

end Kernel.InOrder

theorem Kernel.callAliasing : Kernel.CallAliasing := InOrder.callAliasing
