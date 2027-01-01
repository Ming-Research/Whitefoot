module

public import Whitefoot.OwnProofs.CallKeeps
public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.CallWrites

/-!
# A passed reference is valid when the callee returns (#2030)

A call binds each reference it passes a second time, under the parameter's
entry name (`entryName`), and a postcondition reads the reference there [MSR-3].
What that binding selects, its range's base and what it depends on lie in roots
there before the call or in frozen values (`Ongoing.At.passed_old`). A frozen
value stays while the handle the reference records does, which no write of the
call replaces (`Begun.frozen`) [SHARE-1]. So the binding is
still valid in the machine in which the callee's last row has run, where

* no place the call's written paths select lies strictly above a place the
  reference selects;
* none lies at or above its range's base, or a key set or handle it depends on;
* the callee makes no self-tail transfer, which binds the entry names again.

`passed_valid` states it for one reference and for a range, an empty one
included. The first two are what the call's own checks give: they are read
where the call is made, in the store its calling row leaves.
-/

@[expose] public section


namespace Kernel
namespace CallWrites

open StateHeld
open StrandLocal (EvApart Handled)
open FrameStep (Edits get?_of_root get?_of_root?_none)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {R : SeqRun C P Ty} {m m₀ m₁ n : Machine P} {s : StrandId} {st st₀ : Strand P} {f g₀ : Frame P}

/-- A new frame on top. Only the stack and holding are needed here,
even at a point at which the induction has no row to execute. -/
def Entered (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) : Prop :=
  R.At m ∧ m.ended = none ∧ m.strand? s = some st ∧ st.pending = [] ∧ st.mode = .run ∧
    ∃ rest, st.frames = f :: rest

/-- While the callee's own frame runs, what a reference it was passed selects,
its range's base and what it depends on lie in frozen values or in roots there
before the call: no binding of the callee, no object the callee created, and no binding of another
strand. -/
theorem Ongoing.At.passed_old {w : Ongoing R} (at' : w.At m) (reach : R.Reached m)
    (run : Entered R m w.call.strand st f) (here : f.act = w.call.act) {x : String} {v : Held}
    {ts : List Place} (root : m.store.root? (.binding w.call.act (entryName x)) = some v)
    (ht : v.targets = some ts) :
    (∀ q ∈ ts, q.root.isFrozen = true ∨ w.Old q.root) ∧
      ∀ q ∈ v.support.places, q.root.isFrozen = true ∨ w.Old q.root := by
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
      (∀ o, q.root = .state o → ExitFacts.UsesState ts v.support o) →
      q.root.isFrozen = true ∨ w.Old q.root := by
    intro q may out used
    refine (Bool.eq_false_or_eq_true q.root.isFrozen).imp id fun nf => ?_
    cases hr : q.root with
    | binding a y =>
      rw [hr] at may
      have may : R.order.home a.1 = R.order.home f.act.1 ∧ (a = f.act ∨ R.order.rank a < R.order.rank f.act) := may
      have ne : a ≠ f.act := by
        intro same
        simp [outsideAct, hr, same] at out
      show R.order.home a.1 = R.order.home w.call.act.1 ∧ R.order.rank a < R.order.rank w.call.act
      rw [← here]
      exact ⟨may.1, may.2.resolve_left ne⟩
    | state o =>
      have named : Names m.trace f o := .inl ⟨x, k, ts, v.support, last, used o hr⟩
      have opened := WaitingWrites.named_open_at reach run.2.1 run.2.2.1 run.2.2.2.2.1 (g := f) (rest := w.below)
        (by rw [stack]; exact List.suffix_refl _) named
      have held := StateHeld.named_held atomicStackHolds reach run.2.1 run.2.2.1 f
        (by rw [stack]; exact List.mem_cons_self) o named
      exact ⟨by rw [← holding opened]; exact held, opened⟩
    | constant c => exact True.intro
    | frozen o => rw [hr] at nf; cases nf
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

/-! ## The frozen values a reference names -/

/-- The root of a frozen value the reference names. -/
def FrozenNamed (v : Held) (r : Root) : Prop := r.isFrozen = true ∧ ∃ q ∈ v.named, q.root = r

/-- A place a reference depends on, or its range's base, is one it names. -/
theorem support_named {v : Held} {q : Place} (hq : q ∈ v.support.places) : ∃ y ∈ v.named, y.root = q.root := by
  obtain ⟨y, hy, eq⟩ := CallKeeps.names_named (z := q.below [Layout.slots]) (.inr ⟨q, hq, rfl⟩)
  exact ⟨y, hy, eq.symm⟩

/-- An event apart from more roots is apart from fewer. -/
theorem apart_sub {Z Z' : Root → Prop} {e : Event} (sub : ∀ r, Z' r → Z r) (apart : EvApart Z e) : EvApart Z' e :=
  ⟨fun q ts b kind z => apart.1 q ts b kind (sub _ z), fun a kind ne z => apart.2.1 a kind ne (sub _ z),
    fun rs kind x hx z => apart.2.2.1 rs kind x hx (sub _ z), fun o kind z => apart.2.2.2 o kind (sub _ z)⟩

/-- A place that does not cover `q` replaces no proper ancestor of its slots. -/
theorem spared_slots {c q : Place} (no : c.covers q = false) : RowKept.Protected c (q.below [Layout.slots]) := by
  intro r hr lt he
  rcases cover_one hr with up | rfl
  · rw [ov_covers_trans he up] at no
    cases no
  · exact Nat.lt_irrefl _ lt

/-- A step leaves each frozen value a stored handle names, and records no event
there. -/
theorem step_calm (here : R.Reached m) {src : StepSource} (go : R.Goes m src n)
    (next : R.Edge m src n) : HandlesKept m.store n.store ∧
      ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled m.store) e := by
  have run := allAgree_of_agreeing returnAgrees R m here
  cases here.2.2.1.steps go with
  | shift sh =>
    obtain ⟨es, trace, separate⟩ :=
      (OtherStrands.shift_quiet_of (Z := Handled m.store) here.2.2.1 sh
        (fun _ _ _ ⟨_, _, eq, _⟩ => by cases eq)).events
    exact ⟨(.of_all fun _ => sh.root fun _ _ _ eq => nomatch eq), es, trace, fun e he => (separate e he).1⟩
  | honest step =>
    cases src with
    | strand s =>
      have byStep : stepBy R.code R.env m s = some n := step
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
      obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
      exact ⟨FrozenSteps.handles_by here run byStep,
        FrozenFrames.step_events ⟨here, run.agree, found, byStep, run.share, run, next, go⟩⟩
    | host s =>
      exact ⟨FrozenSteps.handles_production here run step,
        FrozenFrames.production_events here run (ExitHistory.recording here) step⟩
    | terminate =>
      obtain ⟨status, _, _, _, _, _, store, trace⟩ := stepAt_terminate step
      refine ⟨.of_all fun _ => by rw [store], [⟨[], .hostTermination status, [], true⟩], ?_, fun e he => ?_⟩
      · rw [trace (ExitHistory.recording here)]
        apply Array.ext'
        simp
      rw [List.mem_singleton.mp he]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction

/-- **A call keeps the frozen values a live reference names**, where no place
the call writes covers a key set or handle the reference depends on: it stays
live, each such value stays as it is, and no event names one [SHARE-1]. -/
theorem frozen_through {w : Ongoing R} {v : Held}
    (old : ∀ q ∈ v.selectors, q.root.isFrozen = false → w.Old q.root)
    (support : ∀ c, w.chosen c → ∀ q ∈ v.selectors, c.covers q = false) (at' : w.At m)
    (start : R.At m)
    (path : RunDirectPath R w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) (live : selectorRootsLive R.lent m.store v = true) :
    selectorRootsLive R.lent n.store v = true ∧
      (∀ q ∈ v.named, q.root.isFrozen = true → n.store.root? q.root = m.store.root? q.root) ∧
      ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (FrozenNamed v) e := by
  induction path with
  | refl => exact ⟨live, fun _ _ _ => rfl, [], by simp, fun _ he => by cases he⟩
  | step m m' n src step deep direct rest ih =>
    have here : R.Reached m := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest.above))
    have next : R.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above rest.above)
    have goes' : w.below = [] → m'.ended = none := fun empty => goes_before next.2.2.1 rest.above (goes empty)
    have one : RunDirectPath R w.call.strand w.call.depth m m' := .step _ _ _ src step deep direct (.refl _)
    obtain ⟨handles, new, grows, calm⟩ := step_calm here step (next.edge here.2.2.1 step)
    have handled : ∀ q ∈ v.named, q.root.isFrozen = true → Handled m.store q.root := by
      intro q hq inside
      cases eq : q.root with
      | frozen o =>
        obtain ⟨p, held⟩ := Anchors.object_held
          (lentKept here (allAgree_of_agreeing returnAgrees R m here)).lentIn live hq eq
        exact ⟨o, p, rfl, held⟩
      | _ => rw [eq] at inside; cases inside
    have same : ∀ q ∈ v.named, q.root.isFrozen = true → m'.store.root? q.root = m.store.root? q.root := by
      intro q hq inside
      obtain ⟨o, p, eq, held⟩ := handled q hq inside
      rw [eq]
      exact handles p o held
    have slots : ∀ q ∈ v.selectors, q.root.isFrozen = false → m.store.get? q ≠ none →
        Edits (fun p _ => RowKept.Protected p (q.below [Layout.slots])) q.root m.store m'.store := by
      intro q hq nf some_
      have there : Standing q.root m.store := by
        intro act name eq
        refine here.2.2.1.inv.bound act name ?_
        rw [← eq]
        cases held : m.store.root? q.root with
        | some _ => rfl
        | none => exact absurd (get?_of_root?_none held) some_
      refine (at'.moves start one next goes' (old q hq nf) there).2.1.mono ?_
      rintro p u ⟨c, hc, over⟩
      exact CallKeeps.protected_under (spared_slots (support c hc q hq)) over
    have still : selectorRootsLive R.lent m'.store v = true := by
      refine Anchors.live_moved (fun q hq back => ?_) (fun q hq nf o get => ?_) (.of_handles handles) live
      · by_cases inside : q.root.isFrozen = true
        · rw [get?_of_root (same q (List.mem_append_right _ hq) inside)]
          exact back
        · exact CallKeeps.heads_kept (Q := fun h => selectorBacked h = true)
            (fun _ _ same old => same.backed_eq.trans old)
            (slots q hq (Bool.eq_false_iff.mpr inside) fun no => by rw [no] at back; cases back) back
      · refine CallKeeps.heads_kept (Q := fun h => h = some (.owned (.handle o))) (fun _ _ same old => ?_)
          (slots q hq nf fun no => by rw [no] at get; cases get) get
        subst old
        cases same
        rfl
    obtain ⟨last, kept, more, grows', calm'⟩ := ih (at'.steps start one next goes').1 (start.tail step) reach goes still
    refine ⟨last, fun q hq inside => (kept q hq inside).trans (same q hq inside), new ++ more,
      by rw [grows', grows]; simp, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · refine apart_sub ?_ (calm e he)
      rintro r ⟨inside, q, hq, rfl⟩
      exact handled q hq inside
    · exact calm' e he

/-- A row leaves every frozen value and records no event there. -/
theorem row_calm {store : Store} {evs : List RowEvent} {ctl : Control P} (reach : R.Reached n)
    (res : R.result n st f = .ok store evs ctl) (s : StrandId) :
    (∀ o, store.root? (.frozen o) = n.store.root? (.frozen o)) ∧
      ∃ new : List Event, (n.afterRow s store evs).trace = n.trace ++ new.toArray ∧
        ∀ e ∈ new, EvApart (fun r => r.isFrozen = true) e := by
  have exec : execRow st.reach (Code.rowAt R.code f.point f.act) n.store [] = .ok store evs ctl := res
  refine ⟨RowEdit.frozen_root (execRow_frozen exec), ?_⟩
  have writes : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → ¬ a.place.root.isFrozen = true := by
    intro a mem kind inside
    have adm := row_admitted exec a mem kind
    cases eq : a.place.root with
    | frozen o => simp [Access.admitted, eq, kind] at adm
    | _ => rw [eq] at inside; cases inside
  obtain ⟨_, records⟩ := ExitSeparate.row_apart (Z := fun r => r.isFrozen = true) exec writes
  obtain ⟨new, grows, made⟩ := ExitSeparate.afterRow_new n s store evs (ExitHistory.recording reach)
  refine ⟨new, grows, fun e he => ?_⟩
  obtain ⟨ev, mem, kind⟩ := made e he
  have apart := records ev mem
  cases ev with
  | access a u =>
    have kind : e.kind = .access a := kind
    refine ⟨fun _ _ _ no => ?_, fun b is ne => ?_, fun _ no => ?_, fun _ no => ?_⟩
    · rw [kind] at no; cases no
    · rw [kind] at is
      cases is
      exact apart ne
    · rw [kind] at no; cases no
    · rw [kind] at no; cases no
  | refBind r ts base =>
    have kind : e.kind = .refBind r ts base := kind
    refine ⟨fun _ _ _ is => ?_, fun _ no => ?_, fun _ no => ?_, fun _ no => ?_⟩
    · rw [kind] at is
      cases is
      exact apart
    · rw [kind] at no; cases no
    · rw [kind] at no; cases no
    · rw [kind] at no; cases no

/-- An activation that has begun at `m₁` and runs its first row: one a call
makes, or the one the program starts with. The machine's store is `before`
with the arguments bound, and each reference among them is valid. -/
structure Begun (w : Ongoing R) (m₁ : Machine P) (before : Store) (args : List (String × Held)) : Prop where
  under : w.At m₁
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

/-- Each reference among them is live. -/
theorem Begun.live {w : Ongoing R} {before : Store} {args : List (String × Held)} (h : Begun w m₁ before args)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts) :
    selectorRootsLive R.lent m₁.store v = true := by
  obtain ⟨y, g, run, act⟩ := h.running
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  exact FrozenFrames.argument_live h.reached (allAgree_of_agreeing returnAgrees R m₁ h.reached) run.2.1
    (List.mem_of_find?_eq_some run.2.2.1) (g := g) (by rw [stack]; exact List.mem_cons_self)
    (by rw [act]; exact h.root passed) ht

/-- **The frozen values a reference the activation was passed names stay to its
return**, and no event names one, where no place its written paths select covers
a key set or handle the reference depends on. -/
theorem Begun.frozen {w : Ongoing R} {before store : Store} {args : List (String × Held)} {evs : List RowEvent}
    {ctl : Control P} (h : Begun w m₁ before args)
    (path : RunDirectPath R w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : R.Running n w.call.strand st f) (res : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (support : ∀ c, w.chosen c → ∀ q ∈ v.selectors, c.covers q = false) :
    (∀ q ∈ v.named, q.root.isFrozen = true → store.root? q.root = m₁.store.root? q.root) ∧
      ∃ new : List Event, (n.afterRow w.call.strand store evs).trace = m₁.trace ++ new.toArray ∧
        ∀ e ∈ new, EvApart (FrozenNamed v) e := by
  obtain ⟨_, _, run₁, act⟩ := h.running
  obtain ⟨_, places⟩ := h.under.passed_old h.reached run₁ act (h.root passed) ht
  obtain ⟨_, kept, new, grows, calm⟩ := frozen_through
    (fun q hq nf => (places q (List.mem_append_right _ hq)).resolve_left (by rw [nf]; decide))
    support h.under h.reached.2.2.1 path reach
    (fun _ => run.2.1) (h.live passed ht)
  obtain ⟨same, more, longer, quiet⟩ := row_calm reach res w.call.strand
  refine ⟨fun q hq inside => Eq.trans ?_ (kept q hq inside), new ++ more, by rw [longer, grows]; simp, fun e he => ?_⟩
  · cases eq : q.root with
    | frozen o => exact same o
    | _ => rw [eq] at inside; cases inside
  · exact (List.mem_append.mp he).elim (calm e) fun he => apart_sub (fun _ inside => inside.1) (quiet e he)

/-- **A reference an activation was passed is valid at its return.** The entry
binding is the one the activation began with, once its last row has run, where
no place its written paths select lies strictly above what the reference
selects, or at or above its range's base or a key set it depends on. -/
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
  obtain ⟨roots, places⟩ := h.under.passed_old h.reached run₁ act (h.root passed) ht
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt h.reached _ v ts (h.root passed) ht
  obtain ⟨_, events', whole', calm⟩ := h.frozen path reach run res passed ht
    (fun c hc q hq => support c hc q (List.mem_append_right _ hq))
  obtain rfl : events' = events := by
    have eq := congrArg Array.toList (whole'.symm.trans whole)
    simpa using eq
  have through := Ongoing.valid_through (w := w) (F := FrozenNamed v) (.inr ⟨x, rfl⟩)
    (fun q hq => (roots q hq).imp_left fun inside =>
      ⟨inside, q, List.mem_append_left _ (List.mem_append_left _ (by rw [ht]; exact hq)), rfl⟩)
    (fun q hq => (places q hq).imp_left fun inside => ⟨inside, support_named hq⟩) targets support events' bound
    (h.valid _ v ts passed ht) spared calm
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
  refine ⟨pos, at₁, after, ⟨y, g₁, run₁, act⟩, stored, distinct, fun x v ts passed ht => ?_⟩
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
