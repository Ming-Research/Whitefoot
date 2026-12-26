import Whitefoot.OwnProofs.CallReturn
import Whitefoot.OwnProofs.CallWrites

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

namespace Kernel
namespace CallWrites

open StateHeld

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {R : Realized C P Ty} {m m₀ m₁ n : Machine P} {s : StrandId} {st st₀ : Strand P} {f g₀ : Frame P}

/-- While the callee's own frame runs, what a reference it was passed selects,
its range's base and its key sets lie in roots there before the call: no
binding of the callee, no object the callee created, and no binding of another
strand. -/
theorem Ongoing.At.passed_old {w : Ongoing R} (at' : w.At m) (reach : R.Reached m)
    (run : RunningFrame R.code R.env m w.call.strand st f) (here : f.act = w.call.act) {x : String} {v : Held}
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
  simp only [passedOutside, ov_isEntryName, ht, bne_self_eq_false, Bool.true_or, Bool.not_true, Bool.false_or,
    Option.getD_some, Bool.and_eq_true] at outside
  obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt reach _ v ts root ht
  have old : ∀ q : Place, ExitFacts.accessible f.act q.root → outsideAct f.act q = true →
      (∀ o, q.root = .state o → ExitFacts.UsesState ts v.support o) → w.Old q.root := by
    intro q may out used
    cases hr : q.root with
    | binding a y =>
      rw [hr] at may
      have may : a.1 = f.act.1 ∧ a.2 ≤ f.act.2 := may
      have ne : a ≠ f.act := by
        intro same
        simp [outsideAct, hr, same] at out
      show a.1 = w.call.act.1 ∧ a.2 < w.call.act.2
      rw [← here]
      exact ⟨may.1, Nat.lt_of_le_of_ne may.2 fun same => ne (Prod.ext may.1 same)⟩
    | state o =>
      have named : Names m.trace f o := .inl ⟨x, k, ts, v.support, last, used o hr⟩
      have opened := WaitingWrites.named_open reach run (g := f) (rest := w.below)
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
    (called : e.callee = some (callee, writes)) (path : ReachesAbove R.code R.env s st₀.frames.length m₁ n)
    (reach : R.Reached n) (found : n.strand? s = some under) (frames : under.frames = k :: below :: others)
    (waits : below.act = g₀.act) : k.act = (g₀.origin, (m₀.counts g₀.origin).acts) := by
  have run₀ := SharesKept.running_of made pending mode stack
  have after : R.Reached m₁ := made.next_reached
  obtain ⟨_, _, _, at₁⟩ := calling_at run₀ point row caller node last called made.2.2.2.1 after stack
  obtain ⟨atEnd, _⟩ := at₁.steps after.2.2.1 path reach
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
    exact absurd (Nat.lt_of_lt_of_eq lt (congrArg Prod.snd waits)) (Nat.lt_irrefl _)

/-- What `passed_valid` and the facts of a passed value rest on: the call is
under way after its step and at the callee's last row, and the events between
the first and the end of the second spare the roots there before it. -/
theorem call_run {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {ctl : Control P} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : ReachesAbove R.code R.env s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : RunningFrame R.code R.env n s st f) (res : R.result n st f = .ok store evs ctl) :
    ∃ pos : 0 < (m₀.counts g₀.origin).acts,
      (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos).At m₁ ∧
      (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos).At n ∧
      ∃ events : List Event, (n.afterRow s store evs).trace = m₁.trace ++ events.toArray ∧
        ∀ e ∈ events, (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos).Spares e := by
  have run₀ := SharesKept.running_of made pending mode stack
  have after : R.Reached m₁ := made.next_reached
  obtain ⟨b₁, pos, body', at₁⟩ := calling_at run₀ point row caller node last called made.2.2.2.1 after stack
  obtain rfl := Option.some.inj (body.symm.trans body')
  obtain ⟨atEnd, new, grows, spares⟩ := at₁.steps after.2.2.1 path reach
  obtain ⟨more, longer, rows⟩ := ExitSeparate.afterRow_new n s store evs (ExitHistory.recording reach)
  refine ⟨pos, at₁, atEnd, new ++ more, by rw [longer, grows, Array.append_assoc]; simp, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact spares e he
  · obtain ⟨ev, mem, kind⟩ := rows e he
    exact atEnd.row reach (allAgree_of_agreeing returnAgrees R n reach) run res mem kind

/-- The machine after a call's step runs the callee's frame over the store in
which the arguments are bound. -/
theorem call_entered {callers : List (Frame P)} {store₀ : Store} {evs₀ : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume)) :
    m₁.store = bindArgs store₀ (g₀.origin, (m₀.counts g₀.origin).acts) args ∧
      ∃ (y : Strand P) (g₁ : Frame P), RunningFrame R.code R.env m₁ s y g₁ ∧
        g₁.act = (g₀.origin, (m₀.counts g₀.origin).acts) := by
  obtain ⟨⟨_, y, found, still, going, frames⟩, stored, _, _⟩ := made.callControl pending mode stack row
  simp only [Machine.afterRow_counts] at stored frames
  exact ⟨stored, y, _, ⟨made.next_reached.2.2.1, made.callEnded pending mode stack row, found, still, going, _, frames⟩,
    rfl⟩

/-- **A passed reference is valid at the callee's return.** `m₀` makes the call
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
    (plain : ∀ node ∈ b.nodes, node.transfers = false)
    (path : ReachesAbove R.code R.env s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : RunningFrame R.code R.env n s st f) (res : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (targets : ∀ c, CallScope.CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b c → ∀ q ∈ ts,
      machineRel.properPrefix c q = false)
    (support : ∀ c, CallScope.CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b c → ∀ q ∈ v.support.places,
      c.covers q = false) :
    (∃ i, lastBind (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = some (i, ts, v.support)) ∧
      refValid (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = true := by
  have after : R.Reached m₁ := made.next_reached
  obtain ⟨pos, at₁, _, events, whole, spared⟩ :=
    call_run made pending mode stack row point caller node last called body path reach run res
  obtain ⟨stored, y, g₁, run₁, act⟩ := call_entered made pending mode stack row
  obtain ⟨_, _, traced, _⟩ := made.callControl pending mode stack row
  simp only [Machine.afterRow_counts] at traced
  obtain ⟨_, _, _, _, _, distinct, _⟩ := call_entries made.1.1 (SharesKept.running_of made pending mode stack) row
  have root : m₁.store.root? (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = some v := by
    rw [stored]
    exact bindArgs_lookup _ _ _ distinct passed
  obtain ⟨roots, places⟩ := at₁.passed_old after run₁ act root ht
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt after _ v ts root ht
  have valid : refValid m₁.trace (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = true := by
    rw [traced]
    exact bindEvents_valid _ _ _ _ _
      ((Machine.afterRow_record _ _ _ _).trans (ExitHistory.recording made.1)) (.inr ⟨_, v, ts, passed, ht, rfl⟩)
  have through := Ongoing.valid_through (w := calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos)
    (.inr ⟨plain, x, rfl⟩) roots places targets support events bound valid spared
  rw [whole]
  exact ⟨⟨i, through.1⟩, through.2⟩

end CallWrites
end Kernel
