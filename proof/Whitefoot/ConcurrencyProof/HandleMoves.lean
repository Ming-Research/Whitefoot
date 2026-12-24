import Whitefoot.ConcurrencyProof.EndingSteps
import Whitefoot.ConcurrencyProof.HandleHolders
import Whitefoot.ConcurrencyProof.HandleTurns
import Whitefoot.ConcurrencyProof.IndependentReads

/-! # How a step moves handles (#1949)

`handlesMove` proves the lemma `HandlesMove` of `ConcurrencyLemmas.lean`. That
a holder of a handle after a step held one before it or was put one, and that
one before it holds one after or was taken from, are the places, results and
statements of `HandleTurns.lean`. The rest compares counts: the count of an
object's handles is what the machine holds (`HandlesCountedIn`), so where a
step only adds holders (`fewer`) an event adds to the count, where it only
removes some an event ends a handle, and a step that ends a handle
(`ending_split`) has lost a holder, which only its statement or an access
before the end takes.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace HandleSteps

open StepUses
open HandleOrder (create_old life_uses there_of_live live_of_there)
open StrandTrace (mem_events)

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource} {o : ObjId}

/-! ## Counts of a step -/

theorem countable (reach : Reaches c env (Machine.start c) m) : Countable m :=
  ⟨FrameReads.roots_nodup reach, (FrameStep.inv_reaches reach (FrameStep.inv_start c)).bound,
    strandIds_nodup reach⟩

theorem step_running (step : stepAt c env m src = some n) : m.ended = none := by
  cases h : m.ended with
  | none => rfl
  | some v =>
    have none := endedTakesNoStep C P c env m src (by rw [h]; rfl)
    rw [step] at none
    cases none

theorem no_status (step : stepAt c env m src = some n) : m.heldAt o .status = false := by
  simp [Machine.heldAt, step_running step]

/-- An object's record after a step, from the step's events. -/
theorem recorded (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {ob : Obj}
    (found : m.obj? o = some ob) : n.obj? o = some ((stepEvents m n).foldl (Obj.after o) ob) :=
  ((frameFromEvents C P c env m n src reach step).1 o ob found).1

/-! ## The ends of a step -/

/-- A step that ends or closes a handle, or completes a statement, is one that
ends handles. -/
theorem ending_of (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {e : Event}
    (mem : e ∈ stepEvents m n) (ends : ¬ Placid e.kind) :
    ∃ s x, src = .strand s ∧ m.strand? s = some x ∧ StepUses.Ending c m x := by
  obtain ⟨s, x, before, eq, look, from'⟩ := src_of reach step mem fun idle => absurd (placid_of_idle idle) ends
  refine ⟨s, x, eq, look, ?_⟩
  generalize e.kind = k at from' ends
  cases from' with
  | complete _ h => exact h
  | close _ _ h => exact h
  | handleEnd _ _ h => exact h
  | idle h => exact absurd (placid_of_idle h) ends
  | _ => exact absurd (fun _ => ⟨nofun, nofun, nofun⟩) ends

/-- A step that ends handles joins no strand and ends no object's life. -/
theorem ending_apart (reach : Reaches c env (Machine.start c) m) {s : StrandId} {x : Strand P}
    (step : stepAt c env m (.strand s) = some n) (look : m.strand? s = some x) (ends : StepUses.Ending c m x)
    {e : Event} (mem : e ∈ stepEvents m n) :
    (∀ i, e.kind ≠ .join i) ∧ ∀ o r, e.kind ≠ .endOfLife o r := by
  constructor
  · intro i kind
    obtain ⟨t, x', ids, cells, next, eq, look', owes, mode, _⟩ := join_source reach step mem kind
    cases eq
    obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
    rcases ends with ⟨_, _, _, owes'⟩ | ⟨_, _, _, _, _, ran, _⟩
    · rw [owes] at owes'
      cases owes'
    · rw [ran.mode] at mode
      cases mode
  · intro q r kind
    obtain ⟨t, x', before, eq, look', from'⟩ := src_of reach step mem fun idle => by
      have := idle q
      rw [kind, life_uses] at this
      cases this
    cases eq
    obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
    rw [kind] at from'
    have owed : ∃ r' rest, x.pending = .endOfLife q r' :: rest := by
      cases from' with
      | idle h =>
        have := h q
        rw [life_uses] at this
        cases this
      | life owes _ _ => exact ⟨_, _, owes⟩
    obtain ⟨r', rest, owes⟩ := owed
    rcases ends with ⟨_, _, _, owes'⟩ | ⟨_, _, _, _, _, ran, _⟩
    · rw [owes] at owes'
      cases owes'
    · rw [ran.owes] at owes
      cases owes

/-- A step's end of a handle to `o` takes one from its count. -/
theorem ending_less (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {e : Event}
    (mem : e ∈ stepEvents m n) (kind : e.kind = .handleEnd o ∨ e.kind = .close o ∨ e.kind = .atomicEnd o) :
    n.outstanding o < m.outstanding o := by
  have ends : ¬ Placid e.kind := fun h => by
    obtain ⟨a, b, d⟩ := h o
    rcases kind with k | k | k
    · exact a k
    · exact b k
    · exact d k
  obtain ⟨s, x, rfl, look, ending⟩ := ending_of reach step mem ends
  obtain ⟨es, fs, os, tr, calm, last, count⟩ :=
    ending_split step look ending (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  rw [StepCounts.stepEvents_append tr] at mem
  rcases List.mem_append.mp mem with h | h
  · exact absurd (calm e h) ends
  · obtain ⟨q, hq, k⟩ := last e h
    have same : q = o := by
      rcases kind with k' | k' | k' <;> rcases k with k | k | k <;> rw [k'] at k <;> cases k <;> rfl
    subst same
    have := count q
    have := List.count_pos_iff.mpr hq
    omega

/-- A step accesses what it writes or consumes before it ends a handle. -/
theorem ending_after (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {j : Nat}
    {e d : Event} (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e) (ends : ¬ Placid e.kind)
    (mem : d ∈ stepEvents m n) {a : Access} (kind : d.kind = .access a) :
    ∃ l, m.trace.size ≤ l ∧ l < j ∧ n.trace[l]? = some d := by
  obtain ⟨s, x, rfl, look, ending⟩ := ending_of reach step (mem_events low hj) ends
  obtain ⟨es, fs, os, tr, calm, last, _⟩ :=
    ending_split step look ending (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have at' : ∀ q, n.trace[m.trace.size + q]? = (es ++ fs)[q]? := by
    intro q
    rw [← Array.getElem?_toList, tr, List.getElem?_append_right (by simp)]
    simp
  rw [StepCounts.stepEvents_append tr] at mem
  have early : d ∈ es := by
    rcases List.mem_append.mp mem with h | h
    · exact h
    · obtain ⟨q, _, k⟩ := last d h
      rw [kind] at k
      rcases k with k | k | k <;> cases k
  obtain ⟨i, hi⟩ := List.getElem?_of_mem early
  have below : i < es.length := (List.getElem?_eq_some_iff.mp hi).1
  have late : ¬ j - m.trace.size < es.length := by
    intro lt
    have here := at' (j - m.trace.size)
    rw [Nat.add_sub_cancel' low, hj, List.getElem?_append_left lt] at here
    exact ends (calm e (List.mem_of_getElem? here.symm))
  refine ⟨m.trace.size + i, Nat.le_add_right _ _, by omega, ?_⟩
  rw [at', List.getElem?_append_left below]
  exact hi

/-! ## The clauses -/

section
variable (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
include reach step

/-- Each holder after a step was one before, or the step put the handle
there. -/
theorem holders_gain (h : HandleHolder) (held : n.heldAt o h = true) :
    m.heldAt o h = true ∨ m.puts n src o h = true := by
  cases h with
  | place p => exact places_gain reach step held
  | result s =>
    by_cases was : m.heldAt o (.result s) = true
    · exact .inl was
    · by_cases e : s = src.concerns
      · refine .inr ?_
        have was : m.heldAt o (.result s) = false := by simpa using was
        simp only [Machine.puts, was, Bool.not_false, Bool.and_true]
        exact beq_iff_eq.mpr e
      · exact absurd (results_gain reach step e held) was
  | statement s =>
    refine (statements_gain reach step held).imp_right fun ⟨e, d, hd, kind⟩ => ?_
    simp only [Machine.puts, Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr e, List.any_eq_true.mpr ⟨d, hd, beq_iff_eq.mpr kind⟩⟩
  | status => exact .inr rfl

/-- Each holder before a step is one after it, or the step took the handle. -/
theorem holders_lose (h : HandleHolder) (held : m.heldAt o h = true) :
    n.heldAt o h = true ∨ m.takes n src o h = true := by
  cases h with
  | place p => exact places_lose reach step held
  | result s =>
    refine (results_lose reach step held).imp (·.1) fun ⟨d, hd, kind⟩ => ?_
    exact List.any_eq_true.mpr ⟨d, hd, beq_iff_eq.mpr kind⟩
  | statement s =>
    refine (statements_lose reach step held).imp_right fun ⟨e, d, hd, kind⟩ => ?_
    simp only [Machine.takes, Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr e, List.any_eq_true.mpr ⟨d, hd, beq_iff_eq.mpr kind⟩⟩
  | status =>
    rw [no_status step] at held
    cases held

/-- A result held before and after a step is the same. -/
theorem results_same {s : StrandId} (before : m.heldAt o (.result s) = true)
    (after : n.heldAt o (.result s) = true) : n.strand? s = m.strand? s := by
  rcases results_lose reach step before with ⟨_, same⟩ | joined
  · exact same
  · rw [joined_result reach step joined] at after
    cases after

/-- What a step takes, but for a statement it completes, a holder does not
hold after it, unless the step puts it there again. -/
theorem taken_gone (h : HandleHolder) (held : m.heldAt o h = true) (takes : m.takes n src o h = true)
    (puts : m.puts n src o h = false) :
    n.heldAt o h = false ∨ ∃ e ∈ stepEvents m n, e.kind = .atomicEnd o := by
  cases h with
  | place p =>
    refine .inl (Bool.eq_false_iff.mpr fun after => ?_)
    have i : In n.store p o := of_decide_eq_true after
    simp only [Machine.takes, Bool.or_eq_true] at takes
    rcases takes with acc | root
    · obtain ⟨e, he, t⟩ := List.any_eq_true.mp acc
      have took : Took ((stepEvents m n).map (·.kind)) p := by
        cases k : e.kind with
        | access a =>
          simp only [k, Bool.and_eq_true] at t
          exact ⟨a, List.mem_map.mpr ⟨e, he, k⟩, t.1, t.2⟩
        | _ => simp [k] at t
      rcases (placed reach step o).used p took i with ⟨a, mem, w, covers⟩ | ⟨act, k, root, fresh⟩
      · obtain ⟨d, hd, kind⟩ := List.mem_map.mp mem
        have : m.puts n src o (.place p) = true := by
          simp only [Machine.puts, Bool.or_eq_true]
          exact .inl (List.any_eq_true.mpr ⟨d, hd, by simp [kind, w, covers]⟩)
        rw [puts] at this
        cases this
      · exact fresh (held_act reach held root)
    · cases r : p.root with
      | binding act k =>
        obtain ⟨t, q⟩ := act
        simp only [r, Bool.and_eq_true, beq_iff_eq] at root
        obtain ⟨rfl, root⟩ := root
        obtain ⟨e, he, kind⟩ := List.any_eq_true.mp root
        rw [joined_places reach step ⟨e, he, beq_iff_eq.mp kind⟩ r] at after
        cases after
      | _ => simp [r] at root
  | result s =>
    obtain ⟨e, he, kind⟩ := List.any_eq_true.mp (show (stepEvents m n).any (·.kind == .join s) = true from takes)
    exact .inl (joined_result reach step ⟨e, he, beq_iff_eq.mp kind⟩)
  | statement s =>
    simp only [Machine.takes, Bool.and_eq_true] at takes
    obtain ⟨e, he, kind⟩ := List.any_eq_true.mp takes.2
    exact .inr ⟨e, he, beq_iff_eq.mp kind⟩
  | status => cases takes

/-- What a step puts, but for a statement it begins, a holder did not hold
before it, unless the step took it from there. -/
theorem put_new (h : HandleHolder) (puts : m.puts n src o h = true) (takes : m.takes n src o h = false) :
    m.heldAt o h = false ∨ ∃ e ∈ stepEvents m n, e.kind = .atomicBegin o := by
  cases h with
  | place p =>
    refine .inl (Bool.eq_false_iff.mpr fun before => ?_)
    simp only [Machine.puts, Bool.or_eq_true] at puts
    rcases puts with acc | root
    · obtain ⟨e, he, t⟩ := List.any_eq_true.mp acc
      have : m.takes n src o (.place p) = true := by
        simp only [Machine.takes, Bool.or_eq_true]
        refine .inl (List.any_eq_true.mpr ⟨e, he, ?_⟩)
        cases k : e.kind with
        | access a =>
          simp only [k, Bool.and_eq_true, beq_iff_eq] at t
          simp [Access.writes, t.1, t.2]
        | _ => simp [k] at t
      rw [takes] at this
      cases this
    · cases r : p.root with
      | binding act k =>
        have there := held_act reach before r
        simp [r, there] at root
      | _ => simp [r] at root
  | result s =>
    simp only [Machine.puts, Bool.and_eq_true, Bool.not_eq_true'] at puts
    exact .inl puts.2
  | statement s =>
    simp only [Machine.puts, Bool.and_eq_true] at puts
    obtain ⟨e, he, kind⟩ := List.any_eq_true.mp puts.2
    exact .inr ⟨e, he, beq_iff_eq.mp kind⟩
  | status => exact .inl (no_status step)

/-- A step that puts a handle and takes none makes one. -/
theorem put_makes (counted : HandlesCountedIn m) (counted' : HandlesCountedIn n) (live : n.liveAt o = true)
    (h : HandleHolder) (held : n.heldAt o h = true) (puts : m.puts n src o h = true)
    (none' : ∀ h', m.heldAt o h' = true → m.takes n src o h' = false) :
    ∃ e ∈ stepEvents m n, e.kind = .create o ∨ e.kind = .share o ∨ e.kind = .atomicBegin o := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨ob', found', live'⟩ := there_of_live live
  cases found : m.obj? o with
  | none =>
    obtain ⟨i, e, hi, kind⟩ := HandlePlaces.creation_of (reach.tail step) (o := o) (by rw [found']; exact nofun)
    by_cases low : m.trace.size ≤ i
    · exact no ⟨e, mem_events low hi, .inl kind⟩
    · obtain ⟨more, tr⟩ := prefix_of_reaches reach ((Reaches.refl m).tail step)
      have old : m.trace[i]? = some e := by
        rw [← Array.getElem?_toList] at hi ⊢
        rw [← tr, List.getElem?_append_left (by simpa using Nat.lt_of_not_le low)] at hi
        exact hi
      exact create_old reach old kind found
  | some ob =>
    have after := recorded reach step found
    rw [found'] at after
    obtain rfl := Option.some.inj after
    have less := fold_fewer (o := o) (es := stepEvents m n) (fun e he =>
      ⟨fun k => no ⟨e, he, .inr (.inl k)⟩, fun k => no ⟨e, he, .inr (.inr k)⟩⟩) ob
    have was := fold_live live'
    rw [counted' o _ found' live', counted o ob found was] at less
    have kept : ∀ h', m.heldAt o h' = true → n.heldAt o h' = true := fun h' before =>
      (holders_lose reach step h' before).resolve_right (by rw [none' h' before]; exact nofun)
    have all : Kept o m n :=
      { status := no_status step
        places := fun p => kept _
        results := fun s before => ⟨kept _ before, fun y z hy hz => by
          rw [results_same reach step before (kept _ before), hy] at hz
          rw [Option.some.inj hz]⟩
        statements := fun s => kept _ }
    have more := (fewer all (countable reach) (countable (reach.tail step))).2 ⟨h, held, ?_⟩
    · omega
    · by_cases before : m.heldAt o h = true
      · rcases put_new reach step h puts (none' h before) with new | ⟨e, he, kind⟩
        · exact new
        · exact (no ⟨e, he, .inr (.inr kind)⟩).elim
      · simpa using before

/-- A step that takes a handle and leaves one only where one was before ends
one. -/
theorem take_fewer (counted : HandlesCountedIn m) (counted' : HandlesCountedIn n) (live : m.liveAt o = true)
    (live' : n.liveAt o = true) (h : HandleHolder) (held : m.heldAt o h = true)
    (takes : m.takes n src o h = true)
    (kept : ∀ h', n.heldAt o h' = true → m.heldAt o h' = true)
    (puts : n.heldAt o h = true → m.puts n src o h = false) :
    ∃ e ∈ stepEvents m n, e.kind = .handleEnd o := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨ob, found, was⟩ := there_of_live live
  obtain ⟨ob', found', now⟩ := there_of_live live'
  have after := recorded reach step found
  rw [found'] at after
  obtain rfl := Option.some.inj after
  have more := fold_more (o := o) (es := stepEvents m n) (fun e he k => no ⟨e, he, k⟩) ob
  have gone : n.heldAt o h = false := by
    refine Bool.eq_false_iff.mpr fun after => ?_
    rcases taken_gone reach step h held takes (puts after) with g | ⟨e, he, kind⟩
    · rw [after] at g
      cases g
    · have less := ending_less reach step he (.inr (.inr kind))
      simp only [Machine.outstanding, found, found', Option.map_some, Option.getD_some] at less
      omega
  have all : Kept o n m :=
    { status := Bool.eq_false_iff.mpr fun after => by
        have := kept _ after
        rw [no_status step] at this
        cases this
      places := fun p => kept _
      results := fun s after => ⟨kept _ after, fun y z hy hz => by
        rw [results_same reach step (kept _ after) after, hz] at hy
        rw [Option.some.inj hy]⟩
      statements := fun s => kept _ }
  have less := (fewer all (countable (reach.tail step)) (countable reach)).2 ⟨h, held, gone⟩
  rw [counted' o _ found' now, counted o ob found was] at more
  omega

/-- A step that takes a handle and puts none ends one. -/
theorem take_ends (counted : HandlesCountedIn m) (counted' : HandlesCountedIn n) (live : m.liveAt o = true)
    (live' : n.liveAt o = true) (h : HandleHolder) (held : m.heldAt o h = true)
    (takes : m.takes n src o h = true)
    (none' : ∀ h', n.heldAt o h' = true → m.puts n src o h' = false) :
    ∃ e ∈ stepEvents m n, e.kind = .handleEnd o :=
  take_fewer reach step counted counted' live live' h held takes
    (fun h' after => (holders_gain reach step h' after).resolve_right (by rw [none' h' after]; exact nofun))
    (none' h)

/-- A step ends or closes a handle only of an object that lives, and one its
strand's statement held or a place it wrote or consumed before. -/
theorem end_held (counted : HandlesCountedIn m) (counted' : HandlesCountedIn n) (there : m.obj? o ≠ none)
    {j : Nat} {e : Event} (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e)
    (kind : e.kind = .handleEnd o ∨ e.kind = .close o) :
    m.liveAt o = true ∧ (m.heldAt o (.statement src.concerns) = true ∨
      ∃ (p : Place) (l : Nat) (d : Event) (a : Access), m.heldAt o (.place p) = true ∧ m.trace.size ≤ l ∧
        l < j ∧ n.trace[l]? = some d ∧ d.kind = .access a ∧ a.writes = true ∧ a.place.covers p = true) := by
  have mem := mem_events low hj
  have ends : ¬ Placid e.kind := fun h => kind.elim (h o).1 (h o).2.1
  have less := ending_less reach step mem (kind.imp_right .inl)
  cases found : m.obj? o with
  | none => exact absurd found there
  | some ob =>
  have found' := recorded reach step found
  have dead := (OtherStep.Inv.path reach (OtherStep.Inv.start c)).dead
  simp only [Machine.outstanding, found, found', Option.map_some, Option.getD_some] at less
  have was : ob.live = true := by
    cases l : ob.live with
    | true => rfl
    | false =>
      have := dead o ob found l
      omega
  refine ⟨live_of_there found was, Classical.byContradiction fun no => ?_⟩
  obtain ⟨s, x, rfl, look, ending⟩ := ending_of reach step mem ends
  have now : ((stepEvents m n).foldl (Obj.after o) ob).live = true :=
    fold_lives (fun d hd r => (ending_apart reach step look ending hd).2 o r) was
  have joins : ∀ i, ¬ ∃ d ∈ stepEvents m n, d.kind = .join i := fun i ⟨d, hd, k⟩ =>
    (ending_apart reach step look ending hd).1 i k
  have kept : ∀ h', m.heldAt o h' = true → n.heldAt o h' = true := by
    intro h' before
    cases h' with
    | place p =>
      refine (places_lose reach step before).resolve_right fun takes => ?_
      simp only [Machine.takes, Bool.or_eq_true] at takes
      rcases takes with acc | root
      · obtain ⟨d, hd, t⟩ := List.any_eq_true.mp acc
        cases k : d.kind with
        | access a =>
          simp only [k, Bool.and_eq_true] at t
          obtain ⟨l, hl, lt, look'⟩ := ending_after reach step low hj ends hd k
          exact no (.inr ⟨p, l, d, a, before, hl, lt, look', k, t.1, t.2⟩)
        | _ => simp [k] at t
      · cases r : p.root with
        | binding act k =>
          simp only [r, Bool.and_eq_true] at root
          obtain ⟨d, hd, kind⟩ := List.any_eq_true.mp root.2
          exact joins _ ⟨d, hd, beq_iff_eq.mp kind⟩
        | _ => simp [r] at root
    | result t => exact ((results_lose reach step before).resolve_right (joins t)).1
    | statement t =>
      refine (statements_lose reach step before).resolve_right fun ⟨eq, _⟩ => ?_
      subst eq
      exact no (.inl before)
    | status =>
      rw [no_status step] at before
      cases before
  have all : Kept o m n :=
    { status := no_status step
      places := fun p => kept _
      results := fun t before => ⟨kept _ before, fun y z hy hz => by
        rw [results_same reach step before (kept _ before), hy] at hz
        rw [Option.some.inj hz]⟩
      statements := fun t => kept _ }
  have more := (fewer all (countable reach) (countable (reach.tail step))).1
  rw [counted' o _ found' now, counted o ob found was] at less
  omega

end

end HandleSteps

open HandleSteps in
/-- How a step moves handles. -/
theorem handlesMove : HandlesMove := by
  intro C P _ c env m n src reach step counted counted' o
  exact ⟨fun _ => holders_gain reach step, fun _ => holders_lose reach step,
    put_makes reach step counted counted', take_ends reach step counted counted',
    fun there _ _ => end_held reach step counted counted' there⟩

end Kernel
