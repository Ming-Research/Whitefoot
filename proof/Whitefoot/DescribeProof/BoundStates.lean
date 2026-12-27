import Whitefoot.ConcurrencyProof.HandleTurns
import Whitefoot.ConcurrencyProof.LateSteps
import Whitefoot.ConcurrencyProof.StepEvents
import Whitefoot.DescribeProof.History
import Whitefoot.OwnProofs.RowOuterEntry
import Whitefoot.OwnProofs.StateHeld

/-!
# Object states selected by a binding record (part L8, #2187)

A join compares the caller's references by validity in the trace. A
holder the analysis no longer relies on can still be valid in that
trace. Read the selection when the binding is made, before any later
event of the node can invalidate the holder in the analysis.
-/

namespace Kernel.DescribeProof.BoundStates

open ExitFacts StateLanding OtherSteps

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowRun C P Ty)

/-- The origin of a state at formation is either a parameter's entry
record or the statement the running frame itself has open. -/
private theorem held_of_src {ts : List (Loc Ty)} {deps : List (SelectionDep Ty)} {o : ObjId}
    (src : StateLanding.Src d ts deps o) : o ∈ d.st.holding := by
  rcases src with entry | ⟨_, _, held, _⟩
  · obtain ⟨_, live, found, _, _, _, stack⟩ := d.running
    exact StateHeld.named_held atomicStackHolds d.runs live found d.f
      (by rw [stack]; exact List.mem_cons_self) o (.inl entry)
  · exact held

/-- Use the capture immediately after its event, so even a reference
rebound later in this row has a witness for the selection it recorded. -/
theorem source_held {x : RowAccess d} {pre post : List (Ev Ty)} {e : Ev Ty}
    {i : Nat} {name : String} {ts : List Place} {support : RefSupport}
    (split : d.node.evs = pre ++ e :: post) (slot : e.boundRefs[i]? = some name)
    (at_ : x.sourceAt pre e i name ts support) {o : ObjId} (uses : UsesState ts support o) :
    o ∈ d.st.holding := by
  obtain ⟨_, _, _, _, _, _, stack⟩ := d.running
  have tin : TrackedIn d := StateHeld.tracked_in atomicStackHolds d.runs d.running stack
    d.fn d.j d.b d.input d.point d.body d.state
  have bound := List.mem_of_getElem? slot
  obtain ⟨b, found⟩ := bound_found d (pre := pre ++ [e]) (name := name)
    (by rw [List.flatMap_append]; exact List.mem_append_right _ (by simpa using bound))
  have matched := capture_matched d (pre := pre ++ [e]) ⟨post, by rw [split]; simp⟩
    (List.mem_of_find?_eq_some found)
  rw [captures_snoc] at found
  rcases event_found _ _ _ _ _ e found with ⟨_, _, _, targets⟩ | ⟨absent, _⟩
  · cases look : (evStep d.context (d.captures pre).input e).1.holders.find? (·.name == name) with
    | none =>
      obtain ⟨t, mem⟩ := matched.1
      simp [targets, look] at mem
    | some g =>
      have nonempty : ∃ t, t ∈ g.targets := by simpa [targets, look] using matched.1
      have eq : g.name = name := by simpa using List.find?_some look
      obtain ⟨_, _, _, now, sel, reads, snap, formed, picked, keys⟩ := at_
      have fresh := fresh_src d tin split (kept_at d tin split) (List.mem_of_find?_eq_some look)
        (by rw [eq]; exact bound) nonempty (now := now) (sel := sel) (reads := reads)
        (by rw [eq, snap]; exact formed)
      rcases uses with used | ⟨q, mem, root⟩
      · exact held_of_src d (fresh.1 o ((OuterEntry.recordSel_uses picked).mpr used))
      · exact held_of_src d (fresh.2 q (by rw [eq, snap, ← keys]; exact mem) o root)
  · exact absurd bound absent

/-- Ordinary binding records use only states already held. The beginning
of an atomic statement and argument temporaries have their own records. -/
theorem row_held (plain : d.node.beginsAtomic = false) {name : String}
    (user : ∀ i, name ≠ tempName "arg" i) {ts : List Place} {support : RefSupport}
    (mem : RowEvent.refBind (.binding d.f.act name) ts support ∈ d.events)
    {o : ObjId} (uses : UsesState ts support o) : o ∈ d.st.holding := by
  revert mem
  refine execRow_induction d.st.reach d.start d.m.store d.store d.events d.ctl d.result
    (fun _ acc => RowEvent.refBind (.binding d.f.act name) ts support ∈ acc → o ∈ d.st.holding)
    (fun h => absurd h List.not_mem_nil) ?_
  intro row u acc a added next t path step rest ih record
  rcases List.mem_append.mp record with old | new
  · exact ih old
  rcases d.source_records.2 ⟨row, u, acc, a, added, next, t, path, step, rest⟩ _ ts support new with
    transfer | atomic | ⟨pre, e, post, i, y, split, slot, _, source⟩
  · rw [d.nonargument_not_transfer user] at transfer
    cases transfer
  · obtain ⟨_, _, _, last, _⟩ := atomicBindMatches_root atomic
    have begins : d.node.beginsAtomic = true := List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
    rw [plain] at begins
    cases begins
  · exact source_held d split slot source uses

/-- A trace counts a reference that selects the object, even if its
analysis holder is no longer valid. -/
def UsesAt (t : History) (r : Root) (o : ObjId) : Prop :=
  refValid t r = true ∧ ∃ i ts b, lastBind t r = some (i, ts, b) ∧ UsesState ts b o

theorem uses_iff {ts : List Place} {b : RefSupport} {o : ObjId} :
    UsesState ts b o ↔ ∃ p ∈ ts ++ b.places, p.root = .state o := by
  simp only [UsesState, ExitHistory.Selects, RefSupport.places, List.mem_append]
  constructor
  · rintro ((⟨p, hp, root⟩ | ⟨q, base, root⟩) | ⟨p, hp, root⟩)
    · exact ⟨p, .inl hp, root⟩
    · exact ⟨q.toPlace, .inr (.inl (List.mem_map.mpr ⟨q, Option.mem_toList.mpr base, rfl⟩)), root⟩
    · exact ⟨p, .inr (.inr hp), root⟩
  · rintro ⟨p, hp | (hp | hp), root⟩
    · exact .inl (.inl ⟨p, hp, root⟩)
    · obtain ⟨q, mem, rfl⟩ := List.mem_map.mp hp
      exact .inl (.inr ⟨q, Option.mem_toList.mp mem, root⟩)
    · exact .inr ⟨p, hp, root⟩

variable {t : History} {r : Root} {o : ObjId}

theorem state_held {store : Store} (logged : ExitHistory.Logged store t) {holding : List ObjId}
    (held : ∀ o, UsesAt t r o → o ∈ holding) {v : Held} (get : store.root? r = some v)
    (valid : refValid t r = true) : ∀ p ∈ v.places, stateHeld holding p.root := by
  intro p mem
  cases root : p.root with
  | state o =>
    cases ht : v.targets with
    | none =>
      cases v with
      | owned => cases mem
      | ref | range => cases ht
    | some ts =>
      obtain ⟨i, _, last, _⟩ := logged r v ts get ht
      exact held o ⟨valid, i, ts, v.support, last, uses_iff.mpr ⟨p, by simpa [Held.places, ht] using mem, root⟩⟩
  | _ => trivial

/-- Read a valid reference backwards through the events of a step.
Either the step bound it, or it was already valid and the strand did
not complete the statement holding this object during the step. -/
theorem UsesAt.before (events : List Event) (t : History) {i : Nat} {ts : List Place} {b : RefSupport}
    (valid : refValid (t ++ events.toArray) r = true)
    (last : lastBind (t ++ events.toArray) r = some (i, ts, b)) (used : UsesState ts b o) :
    (t.size ≤ i ∧ ∃ e ∈ events, e.kind = .refBind r ts b) ∨
    (UsesAt t r o ∧ lastBind t r = some (i, ts, b) ∧
      ∀ e ∈ events, e.kind = .atomicEnd o → r.strand? ≠ some e.strand) := by
  induction events generalizing t with
  | nil =>
    simp at valid last
    exact .inr ⟨⟨valid, _, _, _, last, used⟩, last, fun _ mem => by cases mem⟩
  | cons e events ih =>
    rw [ConsumeKeeps.append_cons_toArray] at valid last
    rcases ih _ valid last with ⟨le, x, hx, bind⟩ | ⟨⟨before, _⟩, bound, rest⟩
    · exact .inl ⟨Nat.le_trans (by simp) le, x, List.mem_cons_of_mem _ hx, bind⟩
    by_cases same : lastBind (t.push e) r = lastBind t r
    · have previous := same.symm.trans bound
      refine .inr ⟨⟨valid_before same before, i, ts, b, previous, used⟩, previous, ?_⟩
      intro x hx kind
      rcases List.mem_cons.mp hx with eq | mem
      · subst x
        have quiet : Unbinding e := fun _ _ _ eq => by rw [kind] at eq; cases eq
        have calm := (valid_of_push previous quiet before).2.2
        intro strand
        obtain ⟨p, hp, root⟩ := uses_iff.mp used
        have any_ : (ts ++ b.places).any (fun p => p.root == .state o) = true :=
          List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr root⟩
        have ends : completesState r ts b e = true := by
          unfold completesState
          rw [kind]
          exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr strand, any_⟩
        rw [ends] at calm
        cases calm
      · exact rest x mem kind
    · left
      have bind : ∃ q us base, e.kind = .refBind q us base :=
        Classical.byContradiction fun absent =>
          same (last_unbinding fun q us base kind => absent ⟨q, us, base, kind⟩)
      obtain ⟨q, us, base, kind⟩ := bind
      rw [Creation.last_push, kind] at bound
      by_cases eq : q = r
      · subst q
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at bound
        obtain ⟨rfl, rfl, rfl⟩ := bound
        exact ⟨Nat.le_refl _, e, List.mem_cons_self, kind⟩
      · exact (same (by rw [Creation.last_push, kind]; simp [eq])).elim

variable {R : Realized C P Ty} {m : Machine P} {act : ActId} {name : String}

/-- A new record must select a state of a statement the strand has
begun. While the strand waits at the guard it has yet to take effect. -/
def BoundHere (R : Realized C P Ty) (act : ActId) (name : String) : Prop :=
  ∀ m n src, R.Reached m → R.Reached n → stepAt R.code R.env m src = some n → n.ended = none →
    ∀ i ts b, lastBind n.trace (.binding act name) = some (i, ts, b) → m.trace.size ≤ i →
      (∃ e ∈ stepEvents m n, e.kind = .refBind (.binding act name) ts b) →
      ∀ o, UsesState ts b o → n.heldAt o (.statement act.1) = true

/-- From formation up to the next row, the only way to give up a
statement would invalidate the reference. This covers steps of other
strands and steps at a waiting guard as well. -/
theorem held_through (reach : R.Reached m) (bound : BoundHere R act name) :
    m.ended = none → UsesAt m.trace (.binding act name) o → m.heldAt o (.statement act.1) = true := by
  refine reach.invariant (fun n => n.ended = none → UsesAt n.trace (.binding act name) o →
    n.heldAt o (.statement act.1) = true) ?_ ?_
  · rintro _ ⟨_, _, _, _, last, uses⟩
    obtain ⟨_, v, _, arg, ht, rfl⟩ := StartState.last_argument last
    exact absurd uses (StateRuns.start_uses_none (Machine.start_arg (record := true) arg) ht o)
  · rintro u n src here there ih step live ⟨valid, i, ts, b, last, used⟩
    have path := here.2.2.1
    obtain ⟨events, ext⟩ := LateSteps.prefixStep path step
    have trace : n.trace = u.trace ++ events.toArray := by
      apply Array.ext'
      exact ext.symm.trans (FrameStep.trace_toList_append _ _).symm
    have record := last
    rw [trace] at valid record
    rcases UsesAt.before events u.trace valid record used with ⟨le, binding⟩ | ⟨old, _, kept⟩
    · rw [← StepCounts.stepEvents_append ext.symm] at binding
      exact bound u n src here there step live i ts b last le binding o used
    rcases HandleSteps.statements_lose path step (ih (LateSteps.goingBefore step) old) with
      still | ⟨who, e, mem, kind⟩
    · exact still
    rcases StepEvents.source step mem with ⟨made, _⟩ | ⟨_, _, host⟩
    · rw [StepCounts.stepEvents_append ext.symm] at mem
      exact (kept e mem kind (congrArg some (who.trans made.symm))).elim
    · rw [kind] at host
      cases host

/-- At a row the statement has already taken effect. -/
theorem held_running (reach : R.Reached m) (bound : BoundHere R act name)
    (live : m.ended = none) {st : Strand P} (found : m.strand? act.1 = some st) (mode : st.mode = .run)
    (uses : UsesAt m.trace (.binding act name) o) : o ∈ st.holding := by
  obtain ⟨x, look, held⟩ := HandleSteps.statement_iff.mp (held_through reach bound live uses)
  obtain rfl := Option.some.inj (look.symm.trans found)
  exact held.resolve_right (by simp [mode, Mode.begun])

end Kernel.DescribeProof.BoundStates
