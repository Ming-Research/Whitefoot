module

public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.CallWrites

/-!
# A passed reference is valid when the callee returns (#2030)

A call binds each reference it passes a second time, under the parameter's
entry name (`entryName`), and a postcondition reads the reference there [MSR-3].
What that binding selects, its range's base and the key sets it depends on lie
in roots there before the call (`Ongoing.At.passed_old`). So the binding is
still valid in the machine in which the callee's last row has run, where

* no place the call's written paths select lies strictly above a place the
  reference selects;
* none lies at or above its range's base or a key set it depends on;
* the callee makes no self-tail transfer, which binds the entry names again.

`passed_valid` states it for one reference and for a range, an empty one
included. The first two are what the call's own checks give: they are read
where the call is made, in the store its calling row leaves.
-/

@[expose] public section


namespace Kernel
namespace CallWrites

open StateHeld

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {R : SeqRun C P Ty} {m m₀ m₁ n : Machine P} {s : StrandId} {st st₀ : Strand P} {f g₀ : Frame P}

/-- A new frame on top. Only the stack and holding are needed here,
even at a point at which the induction has no row to execute. -/
def Entered (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) : Prop :=
  R.At m ∧ m.ended = none ∧ m.strand? s = some st ∧ st.pending = [] ∧ st.mode = .run ∧
    ∃ rest, st.frames = f :: rest

/-- While the callee's own frame runs, what a reference it was passed selects,
its range's base and its key sets lie in roots there before the call: no
binding of the callee, no object the callee created, and no binding of another
strand. -/
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
theorem Ongoing.At.passed_old {w : Ongoing R} (at' : w.At m) (first : w.first.val = w.call.act.2) (reach : R.Reached m)
    (run : RunningFrame R.code R.env m w.call.strand st f) (here : f.act = w.call.act) {x : String} {v : Held}
=======
theorem Ongoing.At.passed_old {w : Ongoing R} (at' : w.At m) (reach : R.Reached m)
    (run : Entered R m w.call.strand st f) (here : f.act = w.call.act) {x : String} {v : Held}
>>>>>>> de7dcff8b2
    {ts : List Place} (root : m.store.root? (.binding w.call.act (entryName x)) = some v)
    (ht : v.targets = some ts) :
    (∀ q ∈ ts, w.Old q.root) ∧ ∀ q ∈ v.support.places, w.Old q.root := by
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨above, g, shape, act, _, _, holding⟩ := at'.parts run.2.2.1
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at shape order
  obtain ⟨_, _, _, only⟩ := front_order shape order
  obtain ⟨rfl, rfl⟩ := only (here.trans act.symm)
  obtain ⟨_, rfl⟩ := List.cons.inj shape
  rw [← here] at root
  have reachable := StackOrder.targetsAt reach root ht
  have outside : passedOutside f.act (.binding f.act (entryName x), v) = true :=
    List.all_eq_true.mp (StackOrder.passedOutsideAt reach f.act) _ (ov_root?_mem root)
  simp only [passedOutside, ov_isEntryName, ht, bne_self_eq_false, Bool.not_true, Bool.false_or,
    Option.getD_some, Bool.and_eq_true] at outside
  obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt reach _ v ts root ht
  have old : ∀ q : Place, ExitFacts.accessible R.order f.act q.root → outsideAct f.act q = true →
      (∀ o, q.root = .state o → ExitFacts.UsesState ts v.support o) → w.Old q.root := by
    intro q may out used
    cases hr : q.root with
    | binding a y =>
      rw [hr] at may
      have may : R.order.home a.1 = R.order.home f.act.1 ∧ (a = f.act ∨ R.order.rank a < R.order.rank f.act) := may
      have ne : a ≠ f.act := by
        intro same
        simp [outsideAct, hr, same] at out
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
      show a.1 = w.call.act.1 ∧ a.2 < w.first.val
      rw [first, ← here]
      exact ⟨may.1, Nat.lt_of_le_of_ne may.2 fun same => ne (Prod.ext may.1 same)⟩
=======
      show R.order.home a.1 = R.order.home w.call.act.1 ∧ R.order.rank a < R.order.rank w.call.act
      rw [← here]
      exact ⟨may.1, may.2.resolve_left ne⟩
>>>>>>> de7dcff8b2
    | state o =>
      have named : Names m.trace f o := .inl ⟨x, k, ts, v.support, last, used o hr⟩
      have opened := WaitingWrites.named_open_at reach run.2.1 run.2.2.1 run.2.2.2.2.1 (g := f) (rest := w.below)
        (by rw [stack]; exact List.suffix_refl _) named
      have held := StateHeld.named_held atomicStackHolds reach run.2.1 run.2.2.1 f
        (by rw [stack]; exact List.mem_cons_self) o named
      exact ⟨by rw [← holding opened]; exact held, opened⟩
    | constant c => exact True.intro
    | frozen o => rw [hr] at may; exact may
    | word o => rw [hr] at may; exact may
  refine ⟨fun q hq => old q (reachable.1 q hq) (List.all_eq_true.mp outside.1 q hq)
    fun o eq => .inl (.inl ⟨q, hq, eq⟩), fun q hq => old q (reachable.2 q hq)
    (List.all_eq_true.mp outside.2 q hq) fun o eq => ?_⟩
  rcases List.mem_append.mp hq with base | key
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp base
    exact .inl (.inr ⟨b, Option.mem_toList.mp hb, eq⟩)
  · exact .inr ⟨q, key, eq⟩

/-- A frame that runs directly above the caller's, at a machine the call has not
returned by, is of the activation the call began. -/
theorem callee_act {callers others : List (Frame P)} {fn' j' : Nat} {store₀ : Store} {evs₀ : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' : Body Ty} {node' : Node Ty} {e : Ev Ty}
    {callee : Nat} {writes : List (RPlace Ty)} {under : Strand P} {k below : Frame P}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (path : RunDirectPath R s st₀.frames.length m₁ n)
    (reach : R.Reached n) (found : n.strand? s = some under) (frames : under.frames = k :: below :: others)
    (waits : below.act = g₀.act) : k.act = (g₀.origin, (m₀.counts g₀.origin).acts) := by
  have run₀ := SharesKept.running_of made pending mode stack
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨_, _, _, at₁⟩ := calling_at run₀ point row caller node last called made.goes after stack
  obtain ⟨atEnd, _⟩ := at₁.steps after.2.2.1 path reach fun empty =>
    (List.cons_ne_nil _ _ empty).elim
  obtain ⟨above, g, shape, act, _⟩ := atEnd.parts found
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some found)
  rw [frames] at shape order
  cases above with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj shape
    exact act
  | cons z above =>
    obtain ⟨rfl, tail⟩ := List.cons.inj shape
    have order := order.tail
    have old := (front_order (above := above) (g := g) tail order).1 { g₀ with point := resume } List.mem_cons_self
    have lt := ((List.pairwise_cons.mp order).1 _ old).2
    exact absurd (Nat.lt_of_lt_of_eq lt (congrArg R.order.rank waits)) (Nat.lt_irrefl _)

/-- From the machine in which an activation begins to the end of its last row,
the call is under way and each event spares the roots there before it. -/
theorem Ongoing.At.through {w : Ongoing R} {store : Store} {evs : List RowEvent} {ctl : Control P} (at₁ : w.At m₁)
    (after : R.Reached m₁) (path : RunDirectPath R w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : R.Running n w.call.strand st f) (res : R.result n st f = .ok store evs ctl) :
    w.At n ∧ ∃ events : List Event, (n.afterRow w.call.strand store evs).trace = m₁.trace ++ events.toArray ∧
      ∀ e ∈ events, w.Spares e := by
  obtain ⟨atEnd, new, grows, spares⟩ := at₁.steps after.2.2.1 path reach fun _ => run.2.1
  obtain ⟨more, longer, rows⟩ :=
    ExitSeparate.afterRow_new n w.call.strand store evs (ExitHistory.recording reach)
  refine ⟨atEnd, new ++ more, by rw [longer, grows, Array.append_assoc]; simp, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact spares e he
  · obtain ⟨ev, mem, kind⟩ := rows e he
    exact atEnd.row reach (allAgree_of_agreeing returnAgrees R n reach) run res mem kind

/-- Entry copies survive up to the row that returns or replaces their
activation, independently of transfers elsewhere. -/
theorem Ongoing.At.through_same {w : Ongoing R} {store : Store} {evs : List RowEvent} {ctl : Control P} (at₁ : w.At m₁)
    (after : R.Reached m₁) (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : RunningFrame R.code R.env n w.call.strand st f) (res : R.result n st f = .ok store evs ctl)
    (ours : f.act = w.call.act) :
    w.At n ∧ ∃ events : List Event, (n.afterRow w.call.strand store evs).trace = m₁.trace ++ events.toArray ∧
      ∀ e ∈ events, w.Spares e := by
  have same : ∀ k le, (w.atNumber k le).At n → k = w.call.act.2 := by
    intro k le here
    obtain ⟨above, g, shape, act, _⟩ := here.parts run.2.2.1
    obtain ⟨others, frames⟩ := run.2.2.2.2.2
    have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
    rw [frames] at shape order
    have upper := (front_order shape order).2.2.1
    rw [act, ours] at upper
    exact Nat.le_antisymm upper le
  obtain ⟨atEnd, new, grows, spares⟩ := at₁.steps_same after.2.2.1 path reach (fun _ => run.2.1) same
  obtain ⟨more, longer, rows⟩ :=
    ExitSeparate.afterRow_new n w.call.strand store evs (ExitHistory.recording reach)
  refine ⟨atEnd, new ++ more, by rw [longer, grows, Array.append_assoc]; simp, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact spares e he
  · obtain ⟨ev, mem, kind⟩ := rows e he
    exact atEnd.row reach (allAgree_of_agreeing returnAgrees R n reach) run res mem kind

/-- An activation that has begun at `m₁` and runs its first row: one a call
makes, or the one the program starts with. The machine's store is `before`
with the arguments bound, and each reference among them is valid. -/
structure Begun (w : Ongoing R) (m₁ : Machine P) (before : Store) (args : List (String × Held)) : Prop where
  under : w.At m₁
  first : w.first.val = w.call.act.2
  reached : R.Reached m₁
  running : ∃ (y : Strand P) (g : Frame P), Entered R m₁ w.call.strand y g ∧ g.act = w.call.act
  stored : m₁.store = bindArgs before w.call.act args
  distinct : (args.map Prod.fst).Nodup
  valid : ∀ (x : String) (v : Held) (ts : List Place), (x, v) ∈ args → v.targets = some ts →
    refValid m₁.trace (.binding w.call.act x) = true

/-- The machine in which an activation begins holds each argument. -/
theorem Begun.root {w : Ongoing R} {before : Store} {args : List (String × Held)} (h : Begun w m₁ before args)
    {x : String} {v : Held} (mem : (x, v) ∈ args) : m₁.store.root? (.binding w.call.act x) = some v := by
  rw [h.stored]
  exact bindArgs_lookup _ _ _ h.distinct mem

/-- Evidence at the first running frame. Cleanup can remove the preceding
activation and change unrelated roots between binding and readiness. -/
structure ReadyArgs (w : Ongoing R) (m₁ : Machine P) (before : Store) (args : List (String × Held)) : Prop where
  under : w.At m₁
  first : w.first.val = w.call.act.2
  reached : R.Reached m₁
  running : ∃ (y : Strand P) (g : Frame P), RunningFrame R.code R.env m₁ w.call.strand y g ∧ g.act = w.call.act
  root : ∀ {x v}, (x, v) ∈ args → m₁.store.root? (.binding w.call.act x) = some v
  valid : ∀ x v ts, (x, v) ∈ args → v.targets = some ts → refValid m₁.trace (.binding w.call.act x) = true
  selected : ∀ {x v ts}, (x, v) ∈ args → v.targets = some ts → ∀ p ∈ ts, w.Old p.root →
    m₁.store.root? p.root = before.root? p.root

theorem Begun.ready {w : Ongoing R} {before : Store} {args : List (String × Held)}
    (h : Begun w m₁ before args) : ReadyArgs w m₁ before args := by
  refine ⟨h.under, h.first, h.reached, h.running, fun mem => h.root mem, h.valid, ?_⟩
  intro x v ts mem targets p hp old
  rw [h.stored]
  refine bindArgs_other _ _ _ _ fun z eq => ?_
  rw [eq] at old
  exact Ongoing.young (w := w) (a := w.call.act) (x := z) (Nat.le_refl _) old

/-- The binding event is in the entry history. The suffix is exactly
the trace added since that history, including the last row. -/
structure ContractSelection (entry finish : History) (r : Root) (ts : List Place)
    (base : RefSupport) : Prop where
  recorded : ExitFacts.recorded entry 0 r ts base
  valid : refValid entry r = true
  kept : ∃ events : List Event, finish = entry ++ events.toArray ∧
    ∀ e ∈ events, selectionSurvives r ts base e = true

/-- A contract keeps the original selection even when the physical holder
has been dropped. The last frame may bind the same name to another place. -/
theorem ReadyArgs.selection {w : Ongoing R} {before store : Store} {args : List (String × Held)}
    {evs : List RowEvent} {ctl : Control P} (h : ReadyArgs w m₁ before args)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : RunningFrame R.code R.env n w.call.strand st f) (res : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (targets : ∀ c, w.chosen c → ∀ q ∈ ts, machineRel.properPrefix c q = false)
    (support : ∀ c, w.chosen c → ∀ q ∈ v.support.places, c.covers q = false) :
    ContractSelection m₁.trace (n.afterRow w.call.strand store evs).trace
      (.binding w.call.act (entryName x)) ts v.support := by
  obtain ⟨_, _, run₁, act⟩ := h.running
  obtain ⟨roots, places⟩ := h.under.passed_old h.first h.reached run₁ act (h.root passed) ht
  obtain ⟨k, le, last, new, grows, all⟩ :=
    h.under.steps_across h.reached.2.2.1 path reach fun _ => run.2.1
  obtain ⟨more, longer, rows⟩ :=
    ExitSeparate.afterRow_new n w.call.strand store evs (ExitHistory.recording reach)
  refine ⟨ExitHistory.recordedAt h.reached _ v ts (h.root passed) ht, h.valid _ v ts passed ht,
    new ++ more, by rw [longer, grows, Array.append_assoc]; simp, fun e he => ?_⟩
  rcases List.mem_append.mp he with earlier | later
  · obtain ⟨j, hj, _, saved⟩ := all e earlier
    exact saved.selection (ts := ts) (base := v.support) x roots places targets support _
  · obtain ⟨ev, mem, kind⟩ := rows e later
    have saved := last.row reach (allAgree_of_agreeing returnAgrees R n reach) run res mem kind
    exact saved.selection (ts := ts) (base := v.support) x roots places targets support _

/-- **A reference an activation was passed is valid at its return.** The entry
binding is the one the activation began with, once its last row has run, where
no place its written paths select lies strictly above what the reference
selects, or at or above its range's base or a key set it depends on. -/
theorem ReadyArgs.kept {w : Ongoing R} {before store : Store} {args : List (String × Held)} {evs : List RowEvent}
    {ctl : Control P} (h : ReadyArgs w m₁ before args)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : RunningFrame R.code R.env n w.call.strand st f) (res : R.result n st f = .ok store evs ctl)
    (ours : f.act = w.call.act)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (targets : ∀ c, w.chosen c → ∀ q ∈ ts, machineRel.properPrefix c q = false)
    (support : ∀ c, w.chosen c → ∀ q ∈ v.support.places, c.covers q = false) :
    (∃ i, lastBind (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) =
        some (i, ts, v.support)) ∧
      refValid (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) = true := by
  obtain ⟨_, events, whole, spared⟩ := h.under.through_same h.reached path reach run res ours
  obtain ⟨_, _, run₁, act⟩ := h.running
  obtain ⟨roots, places⟩ := h.under.passed_old h.first h.reached run₁ act (h.root passed) ht
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt h.reached _ v ts (h.root passed) ht
  have through := Ongoing.valid_through (w := w) (.inr ⟨x, rfl⟩) roots places targets support events bound
    (h.valid _ v ts passed ht) spared
  rw [whole]
  exact ⟨⟨i, through.1⟩, through.2⟩

/-- Ordinary calls can also use the direct path before identifying the
running activation. -/
theorem Begun.kept {w : Ongoing R} {before store : Store} {args : List (String × Held)} {evs : List RowEvent}
    {ctl : Control P} (h : Begun w m₁ before args)
    (path : RunDirectPath R w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : R.Running n w.call.strand st f) (res : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (targets : ∀ c, w.chosen c → ∀ q ∈ ts, machineRel.properPrefix c q = false)
    (support : ∀ c, w.chosen c → ∀ q ∈ v.support.places, c.covers q = false) :
    (∃ i, lastBind (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) =
        some (i, ts, v.support)) ∧
      refValid (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) = true := by
  obtain ⟨_, events, whole, spared⟩ := h.under.through h.reached path reach run res
  obtain ⟨_, _, run₁, act⟩ := h.running
  obtain ⟨roots, places⟩ := h.under.passed_old h.first h.reached run₁ act (h.root passed) ht
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt h.reached _ v ts (h.root passed) ht
  have through := Ongoing.valid_through (w := w) (.inr ⟨x, rfl⟩) roots places targets support events bound
    (h.valid _ v ts passed ht) spared
  rw [whole]
  exact ⟨⟨i, through.1⟩, through.2⟩

/-- The machine after a call's step runs the callee's frame over the store in
which the arguments are bound. -/
theorem call_entered {callers : List (Frame P)} {store₀ : Store} {evs₀ : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume)) :
    m₁.store = bindArgs store₀ (g₀.origin, (m₀.counts g₀.origin).acts) args ∧
      ∃ (y : Strand P) (g₁ : Frame P), Entered R m₁ s y g₁ ∧
        g₁.act = (g₀.origin, (m₀.counts g₀.origin).acts) := by
  obtain ⟨⟨_, y, found, still, going, frames⟩, stored, _, _⟩ := made.callControl pending mode stack row
  simp only [Machine.afterRow_counts] at stored frames
  exact ⟨stored, y, _, ⟨made.next_reached.2.2.1, made.callEnded pending mode stack row, found, still, going, _, frames⟩,
    rfl⟩

/-- A call begins its callee's activation. -/
theorem call_begun {callers : List (Frame P)} {fn' j' : Nat} {store₀ : Store} {evs₀ : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty} {node' : Node Ty}
    {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (after : R.Reached m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b) :
    ∃ pos : 0 < (m₀.counts g₀.origin).acts,
      Begun (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos) m₁ store₀ args := by
  have run₀ := SharesKept.running_of made pending mode stack
  obtain ⟨b₁, pos, body', at₁⟩ := calling_at run₀ point row caller node last called made.goes after stack
  obtain rfl := Option.some.inj (body.symm.trans body')
  obtain ⟨stored, y, g₁, run₁, act⟩ := call_entered made pending mode stack row
  obtain ⟨_, _, traced, _⟩ := made.callControl pending mode stack row
  simp only [Machine.afterRow_counts] at traced
  obtain ⟨_, _, _, _, _, distinct, _⟩ := call_entries made.1.1 run₀ row
  refine ⟨pos, at₁, rfl, after, ⟨y, g₁, run₁, act⟩, stored, distinct, fun x v ts passed ht => ?_⟩
  rw [traced]
  exact bindEvents_valid _ _ _ _ _
    ((Machine.afterRow_record _ _ _ _).trans (ExitHistory.recording made.1)) (.inr ⟨_, v, ts, passed, ht, rfl⟩)

/-- `Begun.kept` of the activation a call makes: `m₀` makes the call
and `m₁` is the machine after it; `n` is the machine whose row is the callee's
last, with no return of the call between. The entry binding of a reference the
call passes is the one the call made, and valid, once that row has run. -/
theorem passed_valid {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {ctl : Control P} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : RunDirectPath R s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : R.Running n s st f) (res : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (targets : ∀ c, CallScope.CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b c → ∀ q ∈ ts,
      machineRel.properPrefix c q = false)
    (support : ∀ c, CallScope.CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b c → ∀ q ∈ v.support.places,
      c.covers q = false) :
    (∃ i, lastBind (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = some (i, ts, v.support)) ∧
      refValid (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = true := by
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨pos, begun⟩ := call_begun made after pending mode stack row point caller node last called body
  exact begun.kept path reach run res passed ht targets support

end CallWrites
end Kernel
