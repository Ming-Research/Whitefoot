module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.DescribeProof.Formed
public import Whitefoot.DescribeProof.History
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.StateProof.Untouched
public import Whitefoot.ConcurrencyProof.PlainPoints
public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.OwnProofs.OtherStrands

/-!
# Steps of other sources keep a strand's arrival (part L8)

What a step of another strand, or of the host, keeps of the arrival of a
strand whose record it leaves as it was:

- the store at every root the strand can read (`unread_kept`): its own
  bindings, the named constants and the states of the objects it holds. This is
  part L4's isolation of strands, at the machines of a described execution;
- the record of each activation the strand arrives in (`recordOf_same`), so the
  entry store, the places of the roots and the edges the joins took;
- which references are valid in the bindings of its activations
  (`source_elsewhere`): the step puts none there, so none becomes valid;
- what the state at the point reads (`untouched_of_kept`), and that the
  versions follow the store as they did (`versionsFollow_same`), where every
  root of the state is placed under a root the strand can read.

`others_since` puts them together, with the hidden slots, which are bindings of the
activation: it is the clause `others` of `OthersKeep` with one premise more, that
the roots of the state at the strand's point are placed so.
`Others/Places.lean` proves the premise, and `Others/Proved.lean` the other clauses.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof StrandLocal StateProof

namespace DescribeProof
namespace Others

/-! ## The store at the roots a strand can read -/

section Isolation

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P}

/-- A step that is neither one of strand `s` nor the host's production for it
keeps the store at every root `s` can read. -/
theorem source_keeps (reach : R.Reached m) (run : R.AgreedRun m) {src : StepSource}
    (next : R.Edge m src m') (goes : R.Goes m src m') (other : src ≠ .strand s) (away : src ≠ .host s)
    (found : m.strand? s = some st) (busy : st.frames ≠ []) :
      SameOn (Readable R.order.home s st.holding) m.store m'.store := by
  cases reach.2.2.1.steps goes with
  | @shift t _ sh => exact OtherStrands.shift_reads reach.2.2.1 sh (fun e => other (congrArg StepSource.strand e.symm)) _
  | honest step => ?_
  cases src with
  | strand t =>
    have ne : s ≠ t := fun e => other (by rw [e])
    have step' : stepBy R.code R.env m t = some m' := step
    obtain ⟨z, foundT⟩ : ∃ z, m.strand? t = some z := by
      cases h : m.strand? t with
      | some z => exact ⟨z, rfl⟩
      | none =>
        obtain ⟨_, _, raw⟩ := stepBy_next step'
        simp only [stepStrand, h] at raw
        split at raw <;> cases raw
    exact OtherStrands.other_reads_kept ⟨reach, run.agree, foundT, step', run.share, run, next, goes⟩ ne found busy
  | host t =>
    have ne : s ≠ t := fun e => away (by rw [e])
    exact reach.2.2.1.same_of_quiet step
      (OtherStrands.production_quiet reach (ExitHistory.recording reach) step ne found)
  | terminate =>
    obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
    rw [store]
    exact SameOn.refl _

/-- A step into a running machine that leaves the record of strand `s` as it
was is no step of `s` and no production for it. -/
theorem source_other {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (steady : StrandSteps.Steady m) {src : StepSource} (step : stepAt c env m src = some m')
    (live : m'.ended = none) (found : m.strand? s = some st) (same : m'.strand? s = m.strand? s) :
    src ≠ .strand s ∧ src ≠ .host s := by
  constructor
  · intro own
    subst own
    rcases StrandSteps.steadyCount steady step found with ended | ⟨z, now, count⟩
    · rw [live] at ended
      cases ended
    · rw [same, found] at now
      cases now
      exact absurd count (by omega)
  · intro own
    subst own
    obtain ⟨x, k, dest, writes, resume, _, before, _, _, _, mode, strands⟩ := HostCalls.produced_strands step
    have after := Strands.strandAt_setL_self (xs := m.strands)
      (st := { x with mode := .host k dest writes resume (some (env.inputs.hostOutcome x.origin k)) }) before rfl
    rw [← strands] at after
    have eq := Option.some.inj (after.symm.trans (same.trans before))
    cases (show (Mode.host k dest writes resume (some (env.inputs.hostOutcome x.origin k)) : Mode P) =
      .host k dest writes resume none from (congrArg Strand.mode eq).trans mode)

/-- Such a step keeps the store at every root `s` can read. -/
theorem unread_kept (reach : R.Reached m) (run : R.AgreedRun m) {src : StepSource} (next : R.Edge m src m')
    (goes : R.Goes m src m') (live : m'.ended = none) (found : m.strand? s = some st)
    (same : m'.strand? s = m.strand? s) (busy : st.frames ≠ []) :
    SameOn (Readable R.order.home s st.holding) m.store m'.store := by
  have here := reach.2.2.1
  obtain ⟨other, away⟩ : src ≠ .strand s ∧ src ≠ .host s := by
    cases here.steps goes with
    | honest step => exact source_other ⟨here.inv, here.strandIds_nodup⟩ step live found same
    | @shift t _ sh =>
      refine ⟨fun e => ?_, fun e => nomatch e⟩
      obtain rfl : t = s := StepSource.strand.inj e
      rw [sh.now, sh.found] at same
      exact absurd (congrArg Strand.steps (Option.some.inj same)) (Nat.succ_ne_self _)
  exact source_keeps reach run next goes other away found busy

/-- An event that puts no reference into a binding of the activation. -/
def Elsewhere (act : ActId) (e : Event) : Prop := ∀ q ts b, e.kind = .refBind q ts b → ∀ x, q ≠ .binding act x

theorem elsewhere_of_unbinding {act : ActId} {e : Event} (h : OtherSteps.Unbinding e) : Elsewhere act e :=
  fun q ts b kind => (h q ts b kind).elim

omit [DecidableEq Ty] in
/-- A step a strand owes puts no reference into a root. -/
theorem owed_unbinding (record : m.record = true) (found : m.strand? s = some st) (due : st.pending ≠ [])
    (step : stepBy R.code R.env m s = some m') :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e := by
  cases h : st.pending with
  | nil => exact absurd h due
  | cons head tail =>
    cases head with
    | endOfLife o receiver =>
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found h
      obtain ⟨_, new, trace, kinds⟩ := ConsumeKeeps.life_unbinding ends record
      exact ⟨new, by rw [after]; exact trace, kinds⟩
    | release p walk =>
      obtain ⟨m₁, pend, e, released, after⟩ := ConsumeKeeps.release_step_shape step found h
      obtain ⟨store, _, extends', _⟩ := ConsumeKeeps.release_shape released
      obtain ⟨new, trace, kinds⟩ := extends'.trace record
      refine ⟨new, by rw [after]; exact trace, fun x hx => ?_⟩
      rcases kinds x hx with inert | consume
      · exact OtherSteps.unbinding_of_inert inert
      · intro q ts b kind
        rw [kind] at consume
        exact consume
    | drop a =>
      obtain ⟨X, e, _, _, _, after⟩ := OwedRetire.drop_step_shape step found h
      obtain ⟨new, trace, kinds⟩ := OtherSteps.emit_appends m s (activationEnd m a)
      refine ⟨new, by rw [after]; exact trace, fun x hx q ts b kind => ?_⟩
      obtain ⟨roots, eq⟩ := activationEnd_scope (kinds x hx)
      rw [kind] at eq
      cases eq

/-- Events that put no reference into a root, after others that put none. -/
private theorem unbinding_trans {a b c : History}
    (first : ∃ new : List Event, b = a ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e)
    (second : ∃ new : List Event, c = b ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e) :
    ∃ new : List Event, c = a ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e := by
  obtain ⟨xs, rfl, quiet⟩ := first
  obtain ⟨ys, rfl, quiet'⟩ := second
  refine ⟨xs ++ ys, by rw [Array.append_assoc]; simp, fun e he => ?_⟩
  exact (List.mem_append.mp he).elim (quiet e) (quiet' e)

private theorem emit_unbinding (m : Machine P) (s : StrandId) (ks : List EvKind)
    (none_ : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) :
    ∃ new : List Event, (m.emit s ks).trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e := by
  obtain ⟨new, trace, kinds⟩ := OtherSteps.emit_appends m s ks
  exact ⟨new, trace, fun e he => none_ _ (kinds e he)⟩

/-- The writes of values that are no references put none into a root. -/
private theorem writes_unbinding {holding : List ObjId} : ∀ {xs : List (Place × Held)} {m n : Machine P},
    writePairs m s holding xs = .ok n → (∀ q ∈ xs, q.2.targets = none) →
      ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e := by
  intro xs
  induction xs with
  | nil =>
    intro m n wrote _
    simp only [writePairs] at wrote
    cases wrote
    exact ⟨[], by simp, fun _ h => by cases h⟩
  | cons x xs ih =>
    intro m n wrote plain
    obtain ⟨p, v⟩ := x
    simp only [writePairs] at wrote
    split at wrote
    · rename_i first
      refine unbinding_trans ?_ (ih wrote fun q hq => plain q (List.mem_cons_of_mem _ hq))
      have value : v.targets = none := plain (p, v) List.mem_cons_self
      simp only [lifecycleWrite] at first
      split at first
      · cases first
        refine emit_unbinding _ _ _ ?_
        cases path : p.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, path, value, RowEvent.toEvKind]
      · cases first
    · cases wrote

omit [DecidableEq Ty] in
/-- Only the values supplied at this waiting strand matter for the
host's writes. This also applies to a step of a history prefix. -/
theorem production_unbinding_of (step : stepAt R.code R.env m (.host s) = some m')
    (values : ∀ x k dest writes resume, m.strand? s = some x →
      x.mode = .host k dest writes resume none → R.env.inputs.hostValues x.origin k writes = true) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e := by
  obtain ⟨x, k, dest, writes, resume, n, _, found, _, mode, made, rfl⟩ := Strands.stepAt_host step
  obtain ⟨w, wrote, rfl⟩ := HostCalls.produce_step made
  have vals := values x k dest writes resume found mode
  have whole : ∃ new : List Event, w.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e :=
    unbinding_trans (emit_unbinding _ _ _ (by simp))
      (writes_unbinding wrote (HostCalls.host_pairs (at' := x.reached) vals).2)
  obtain ⟨new, trace, quiet⟩ := whole
  refine ⟨new.map fun e => { e with byHost := true }, ?_, fun e he => ?_⟩
  · show (w.markHost m.trace.size).trace = _
    apply Array.ext'
    rw [Machine.markHost_append (m := m) (n := w) (es := new) (by rw [trace]; simp)]
    simp
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    exact quiet z hz

/-- The host's production of an outcome writes owned values, so it puts no
reference into a root. -/
theorem production_unbinding (reach : R.Reached m) (step : stepAt R.code R.env m (.host s) = some m') :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e := by
  apply production_unbinding_of (R := R) step
  intro x k dest writes resume found mode
  exact (HostCalls.supplied_waiting reach.1 reach.2.2.1 (List.mem_of_find?_eq_some found) mode).1

/-- A step into a running machine that is neither one of strand `s` nor the
host's production for it adds no event that ends a reference through a root `s`
can read, or puts one there. -/
theorem source_apart (reach : R.Reached m) (run : R.AgreedRun m) {src : StepSource}
    (next : R.Edge m src m') (goes : R.Goes m src m') (live : m'.ended = none) (other : src ≠ .strand s)
    (away : src ≠ .host s) (found : m.strand? s = some st) (busy : st.frames ≠ []) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable R.order.home s st.holding) e := by
  cases reach.2.2.1.steps goes with
  | @shift t _ sh =>
    obtain ⟨new, trace, apart⟩ :=
      (OtherStrands.shift_quiet reach.2.2.1 sh (fun e => other (congrArg StepSource.strand e.symm)) st.holding).events
    exact ⟨new, trace, fun e he => (apart e he).1⟩
  | honest step => ?_
  cases src with
  | strand t =>
    have ne : s ≠ t := fun e => other (by rw [e])
    have step' : stepBy R.code R.env m t = some m' := step
    obtain ⟨z, foundT⟩ : ∃ z, m.strand? t = some z := by
      obtain ⟨_, _, raw, _⟩ := ConsumeKeeps.stepBy_commit step'
      obtain ⟨z, hz, _⟩ := (stepStrand_next_shape raw).2.1
      exact ⟨z, hz⟩
    exact OtherStrands.other_events_apart ⟨reach, run.agree, foundT, step', run.share, run, next, goes⟩ ne found busy
  | host t =>
    have ne : s ≠ t := fun e => away (by rw [e])
    obtain ⟨new, trace, apart⟩ :=
      (OtherStrands.production_quiet reach (ExitHistory.recording reach) step ne found).events
    exact ⟨new, trace, fun e he => (apart e he).1⟩
  | terminate =>
    have ended := terminate_ended step
    rw [live] at ended
    cases ended

/-- A step of a source that is not strand `s` puts no reference into a binding of an
activation of `s`. -/
theorem source_elsewhere (reach : R.Reached m) (run : R.AgreedRun m) {src : StepSource}
    (next : R.Edge m src m') (goes : R.Goes m src m') (other : src ≠ .strand s)
    (found : m.strand? s = some st) (busy : st.frames ≠ []) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, ∀ a : ActId, R.order.home a.1 = s →
      Elsewhere a e := by
  cases reach.2.2.1.steps goes with
  | @shift t _ sh =>
    obtain ⟨new, trace, apart⟩ :=
      (OtherStrands.shift_quiet reach.2.2.1 sh (fun e => other (congrArg StepSource.strand e.symm)) st.holding).events
    refine ⟨new, trace, fun e he a own q ts b kind x eq => (apart e he).1.1 q ts b kind ?_⟩
    rw [eq]
    exact own
  | honest step => ?_
  cases src with
  | strand t =>
    have ne : s ≠ t := fun e => other (by rw [e])
    have step' : stepBy R.code R.env m t = some m' := step
    obtain ⟨z, foundT⟩ : ∃ z, m.strand? t = some z := by
      obtain ⟨_, _, raw, _⟩ := ConsumeKeeps.stepBy_commit step'
      obtain ⟨z, hz, _⟩ := (stepStrand_next_shape raw).2.1
      exact ⟨z, hz⟩
    by_cases due : z.pending = []
    · obtain ⟨new, trace, apart⟩ := (OtherStrands.step_quiet
        ⟨reach, run.agree, foundT, step', run.share, run, next, goes⟩ due ne found busy).events
      refine ⟨new, trace, fun e he a own q ts b kind x eq => (apart e he).1.1 q ts b kind ?_⟩
      rw [eq]
      exact own
    · obtain ⟨new, trace, quiet⟩ := owed_unbinding (R := R) (ExitHistory.recording reach) foundT due step'
      exact ⟨new, trace, fun e he _ _ => elsewhere_of_unbinding (quiet e he)⟩
  | host t =>
    obtain ⟨new, trace, quiet⟩ := production_unbinding reach step
    exact ⟨new, trace, fun e he _ _ => elsewhere_of_unbinding (quiet e he)⟩
  | terminate =>
    obtain ⟨status, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
    refine ⟨[{ strand := [], kind := .hostTermination status, origin := [], byHost := true }], ?_, fun e he _ _ =>
      elsewhere_of_unbinding fun q ts b kind => ?_⟩
    · rw [trace (ExitHistory.recording reach)]
      simp
    · rw [List.mem_singleton.mp he] at kind
      cases kind

end Isolation

/-! ## The records of a strand's activations -/

section Records

variable {P : Type}

private theorem find_map_ne {α β : Type} [BEq α] [LawfulBEq α] {k k' : α} (ne : k ≠ k') (x : β) :
    ∀ w : List (α × β),
      (w.map fun e => if e.1 == k' then (k', x) else e).find? (·.1 == k) = w.find? (·.1 == k)
  | [] => rfl
  | e :: w => by
    have ih := find_map_ne ne x w
    by_cases h : e.1 = k'
    · rw [List.map_cons, ite_eq_left (beq_iff_eq.mpr h)]
      exact (List.find?_cons_of_neg (by simpa using Ne.symm ne)).trans
        (ih.trans (List.find?_cons_of_neg (by rw [h]; simpa using Ne.symm ne)).symm)
    · rw [List.map_cons, ite_eq_right (fun here => h (beq_iff_eq.mp here)), List.find?_cons, List.find?_cons, ih]

private theorem find_map_self {α β : Type} [BEq α] [LawfulBEq α] {k : α} (x : β) :
    ∀ w : List (α × β), (w.any fun e => e.1 == k) = true →
      (w.map fun e => if e.1 == k then (k, x) else e).find? (·.1 == k) = some (k, x)
  | [], h => by simp at h
  | e :: w, h => by
    by_cases here : e.1 = k
    · simp [here]
    · have rest : (w.any fun e => e.1 == k) = true := by simpa [here] using h
      rw [List.map_cons, ite_eq_right (fun h => here (beq_iff_eq.mp h))]
      exact (List.find?_cons_of_neg (by simpa using here)).trans (find_map_self x w rest)

theorem put_get_ne (w : ArrivalState P) {s t : StrandId} {act act' : ActId} (r : ArrivalRecord P)
    (ne : (s, act) ≠ (t, act')) : (w.put (t, act') r).get (s, act) = w.get (s, act) := by
  unfold ArrivalState.put ArrivalState.get
  split
  · rw [find_map_ne ne]
  · have no : (((t, act') : StrandId × ActId) == (s, act)) = false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
    simp [List.find?_append, no]

theorem put_get_self (w : ArrivalState P) (s : StrandId) (act : ActId) (r : ArrivalRecord P) :
    (w.put (s, act) r).get (s, act) = some r := by
  unfold ArrivalState.put ArrivalState.get
  split
  · rename_i h
    rw [find_map_self r w h]
    rfl
  · rename_i h
    have none_ : w.find? (·.1 == (s, act)) = none := by
      rw [List.find?_eq_none]
      intro e mem here
      exact h (List.any_eq_true.mpr ⟨e, mem, here⟩)
    simp [List.find?_append, none_]

variable [BEq P] [PointReading P] {joinOf : JoinMap P} {preds : P → List P} {opens : P → List (String × String)}

/-- Arrivals of other strands leave a strand's records as they were. -/
theorem arrivalsInto_other {s : StrandId} (act : ActId) (m : Machine P) :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), (∀ a ∈ as, a.strand ≠ s) →
      (arrivalsInto joinOf preds opens w as m).get (s, act) = w.get (s, act)
  | [], _, _ => rfl
  | a :: as, w, h => by
    have ih := arrivalsInto_other act m as (arrivalStep joinOf preds opens w a m)
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine Eq.trans ih ?_
    refine put_get_ne w _ fun e => ?_
    exact h a List.mem_cons_self (congrArg Prod.fst e).symm

/-- An activation that has a record keeps one. -/
theorem arrivalsInto_keeps {s : StrandId} {act : ActId} (m : Machine P) :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), (w.get (s, act)).isSome = true →
      ((arrivalsInto joinOf preds opens w as m).get (s, act)).isSome = true
  | [], _, h => h
  | a :: as, w, h => by
    refine arrivalsInto_keeps m as (arrivalStep joinOf preds opens w a m) ?_
    by_cases here : (s, act) = (a.strand, a.frame.readAct)
    · cases here
      unfold arrivalStep recordKey
      dsimp only
      rw [put_get_self]
      rfl
    · unfold arrivalStep recordKey
      dsimp only
      rw [put_get_ne w _ here]
      exact h

/-- An activation a step arrives in has a record after it. -/
theorem arrivalsInto_arrived {s : StrandId} {act : ActId} (m : Machine P) :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), (∃ a ∈ as, a.strand = s ∧ a.frame.readAct = act) →
      ((arrivalsInto joinOf preds opens w as m).get (s, act)).isSome = true
  | [], _, h => by
    obtain ⟨_, mem, _⟩ := h
    cases mem
  | a :: as, w, ⟨b, mem, strand, frame⟩ => by
    rcases List.mem_cons.mp mem with rfl | later
    · subst strand
      subst frame
      refine arrivalsInto_keeps m as (arrivalStep joinOf preds opens w b m) ?_
      unfold arrivalStep recordKey
      dsimp only
      rw [put_get_self]
      rfl
    · exact arrivalsInto_arrived m as (arrivalStep joinOf preds opens w a m) ⟨b, later, strand, frame⟩

theorem recordsAfter_snoc {last m' : Machine P} :
    ∀ (rest : List (Machine P)) (w : ArrivalState P) (m : Machine P), (m :: rest)[rest.length]? = some last →
      (recordsAfter joinOf preds opens w m (rest ++ [m']))[rest.length]? =
        ((w :: recordsAfter joinOf preds opens w m rest)[rest.length]?).map
          fun u => arrivalsInto joinOf preds opens u (stepArrivals last m') m'
  | [], w, m, h => by
    have e : m = last := by simpa using h
    subst e
    rfl
  | n :: rest, w, m, h => by
    have h' : (n :: rest)[rest.length]? = some last := h
    exact recordsAfter_snoc rest _ n h'

/-- The records after an execution's newest step, from those before it. -/
theorem arrivalRecords_snoc {l : List (Machine P)} {k : Nat} {last m' : Machine P} (len : l.length = k + 1)
    (at_ : l[k]? = some last) :
    (arrivalRecords joinOf preds opens (l ++ [m']))[k + 1]? =
      ((arrivalRecords joinOf preds opens l)[k]?).map
        fun u => arrivalsInto joinOf preds opens u (stepArrivals last m') m' := by
  cases l with
  | nil => cases len
  | cons m rest =>
    obtain rfl : rest.length = k := Nat.succ.inj len
    exact recordsAfter_snoc rest _ m at_

omit [BEq P] [PointReading P] in
/-- A step arrives in no strand whose record it leaves as it was. -/
theorem arrivals_apart {m m' : Machine P} {s : StrandId} (nd : (m'.strands.map (·.id)).Nodup)
    (same : m'.strand? s = m.strand? s) :
    ∀ a ∈ stepArrivals m m', a.strand ≠ s := by
  intro a mem here
  unfold stepArrivals at mem
  split at mem
  · cases mem
  · obtain ⟨z, hz, e⟩ := List.mem_filterMap.mp mem
    have now : m'.strand? z.id = some z := strand?_of_nodup nd hz
    have id : z.id = a.strand := by
      repeat' split at e
      all_goals first
        | (cases e; done)
        | (cases e; rfl)
    have before : m.strand? z.id = some z := by
      rw [id, here] at now ⊢
      rw [← same]
      exact now
    simp [before] at e
    obtain ⟨_, e⟩ := e
    split at e <;> cases e

end Records

/-! ## The readings of an execution's machines -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The record of an activation at an execution's newest machine. -/
def recordOf (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId) (act : ActId) :
    Option (ArrivalRecord SourcePt) :=
  (R.recordsOf src ms).bind (·.get (s, act))

theorem recordsOf_cons (m m0 : Machine SourcePt) (before : List (Machine SourcePt)) :
    R.recordsOf src (m :: m0 :: before) =
      (R.recordsOf src (m0 :: before)).map fun u =>
        arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens u (stepArrivals m0 m) m := by
  show (arrivalRecords _ _ _ (fromStart (m :: m0 :: before)))[before.length + 1]? =
    ((arrivalRecords _ _ _ (fromStart (m0 :: before)))[before.length]?).map _
  rw [fromStart_cons]
  exact arrivalRecords_snoc (by simp [fromStart]) (fromStart_last m0 before)

/-- A step that leaves a strand's record as it was leaves the arrival records
of its activations as they were. -/
theorem recordOf_same {m m0 : Machine SourcePt} {before : List (Machine SourcePt)} {s : StrandId}
    (ex : Execution (R.started src start received) env (m :: m0 :: before))
    (same : m.strand? s = m0.strand? s) (act : ActId) :
    recordOf R src (m :: m0 :: before) s act = recordOf R src (m0 :: before) s act := by
  have nd := strandIds_nodup (execution_reaches ex _ _ (fromStart_last m (m0 :: before)))
  unfold recordOf
  rw [recordsOf_cons]
  cases R.recordsOf src (m0 :: before) with
  | none => rfl
  | some u => exact arrivalsInto_other act m _ u (arrivals_apart nd same)

/-- An activation that has a record keeps one through the execution. -/
theorem recordOf_later {m : Machine SourcePt} {ms : List (Machine SourcePt)} {s : StrandId} {act : ActId}
    (h : (recordOf R src ms s act).isSome = true) : (recordOf R src (m :: ms) s act).isSome = true := by
  cases ms with
  | nil => simp [recordOf, Reader.recordsOf, fromStart, arrivalRecords] at h
  | cons m0 before =>
    unfold recordOf at h ⊢
    rw [recordsOf_cons]
    cases records : R.recordsOf src (m0 :: before) with
    | none =>
      rw [records] at h
      cases h
    | some u =>
      rw [records] at h
      exact arrivalsInto_keeps m _ u h

theorem recordsOf_some (m : Machine SourcePt) :
    ∀ prior : List (Machine SourcePt), ∃ u, R.recordsOf src (m :: prior) = some u
  | [] => ⟨_, rfl⟩
  | m0 :: before => by
    obtain ⟨u, records⟩ := recordsOf_some m0 before
    rw [recordsOf_cons, records]
    exact ⟨_, rfl⟩

/-- The activation a strand that executes a row next arrives in has a record. -/
theorem ready_recorded : ∀ {prior : List (Machine SourcePt)} {m : Machine SourcePt} {s : StrandId}
    {f : Frame SourcePt}, Execution (R.started src start received) env (m :: prior) → Ready m s f →
      (recordOf R src (m :: prior) s f.readAct).isSome = true
  | [], m, s, f, ex, ready => by
    have begun : m = Machine.start (R.started src start received) := ex
    obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
    obtain ⟨a, mem, strand, frame⟩ := startArrivals_of found frames
    exact arrivalsInto_arrived (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) m (startArrivals m) [] ⟨a, mem, strand, by rw [frame]⟩
  | m0 :: before, m, s, f, ex, ready => by
    have ex' : (∃ from_, stepAt (R.started src start received) env m0 from_ = some m) ∧
        Execution (R.started src start received) env (m0 :: before) := ex
    obtain ⟨⟨from_, step⟩, earlier⟩ := ex'
    by_cases same : m.strand? s = m0.strand? s
    · exact recordOf_later (ready_recorded earlier (ready_of_same (running_of_stepAt step) ready same))
    · obtain ⟨a, mem, strand, frame⟩ :=
        stepArrives (execution_reaches earlier _ _ (fromStart_last m0 before)) step ready same
      obtain ⟨u, records⟩ := recordsOf_some (R := R) (src := src) m0 before
      unfold recordOf
      rw [recordsOf_cons, records]
      exact arrivalsInto_arrived m _ u ⟨a, mem, strand, by rw [frame]⟩

/-- Two machines at which an activation has one record read one entry store,
one place of each root and one edge of each join. -/
theorem reading_same {m m' : Machine SourcePt} {prior prior' : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {r : ArrivalRecord SourcePt} (before : recordOf R src (m :: prior) s f.readAct = some r)
    (after : recordOf R src (m' :: prior') s f.readAct = some r) :
    (R.reading src m' prior' s f).entry = (R.reading src m prior s f).entry ∧
      (R.reading src m' prior' s f).place = (R.reading src m prior s f).place ∧
      (R.reading src m' prior' s f).took = (R.reading src m prior s f).took := by
  unfold recordOf at before after
  unfold Reader.reading arrivalRead recordKey
  dsimp only
  rw [before, after]
  exact ⟨rfl, rfl, rfl⟩

/-! ## What a state reads -/

section Reads

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {Z : Root → Prop}

/-- The places a captured reference holds are under the root it was captured
at. -/
theorem captured_roots {ty : σ.Ty} {mode : Option RangeMode} {s : Store} {p : Place} :
    ∀ {h : Held}, captureTyped σ ty mode s p h = true → ∀ q ∈ heldPlaces h, q.root = p.root
  | .owned _, h, _, _ => by cases h
  | .ref q0 _, h, q, mem => by
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.mem_singleton.mp mem, h.1.2]
  | .range b es _, h, q, mem => by
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at h
    cases elem : σ.element ty with
    | none => simp [elem] at h
    | some el =>
    have each := h.2
    rw [elem] at each
    have each' : (es.all fun q => b.covers q && (ownedAt s q).any (fun w => typedHeld σ (.owned w) el)) = true := each
    have under := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each' q mem)).1
    unfold Place.covers at under
    simp only [Bool.and_eq_true, beq_iff_eq] at under
    rw [under.1, h.1.1.1.2]

/-- Every place a covering state reads the store at is under the root one of
its roots is placed at. -/
theorem cover_roots (cover : CoversUnder σ st a v) (placed : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → Z p.root) :
    ∀ q ∈ coverPlaces σ st v a, Z q.root := by
  intro q mem
  unfold coverPlaces at mem
  obtain ⟨r, hr, at_⟩ := List.mem_flatMap.mp mem
  obtain ⟨p, place, agree⟩ := cover.2.2.2.1 r hr
  have readable := placed r hr p place
  unfold RootAgreement at agree
  cases formal : st.formal? r.1 with
  | none =>
    rw [formal, place] at at_
    rw [List.mem_singleton.mp at_]
    exact readable
  | some d =>
    rw [formal] at at_ agree
    dsimp only at at_ agree
    unfold formalAgreement at agree
    dsimp only at agree
    cases capture : contentIn (evalAll σ v st) d.capture with
    | none => simp [capture] at at_
    | some h =>
      rw [capture] at agree
      cases t1 : st.tyOf (entryVerName r.1) with
      | none => simp [t1] at agree
      | some ty =>
        cases t2 : st.tyOf r.2 with
        | none => simp [t1, t2] at agree
        | some current =>
          simp only [t1, t2, Bool.and_eq_true] at agree
          have typed : captureTyped σ ty d.mode a.entry p h = true := agree.1.1.1.1.2
          have held : q ∈ heldPlaces h := by simpa [capture] using at_
          rw [captured_roots typed q held]
          exact readable

/-- Where the store is kept at the roots a state is placed under and at the
named constants, what the state reads is untouched. -/
theorem untouched_of_kept (kept : SameOn Z a.store a'.store)
    (constants : ConstantsKept σ.toRelSetting a.store a'.store) (cover : CoversUnder σ st a v)
    (placed : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → Z p.root) : Untouched σ st v a a' := by
  refine ⟨?_, constants⟩
  unfold untouchedB
  rw [List.all_eq_true]
  intro q mem
  have eq : a'.store.get? q = a.store.get? q := kept.get? q.path (cover_roots cover placed q mem)
  rw [eq]
  cases a.store.get? q with
  | none => rfl
  | some h => cases h <;> simp [sameHeld, Held.same]

/-- A later arrival that a state covers was covered before, where what the
state reads was kept and the state is well formed: the facts read only named
constants of the store. -/
theorem covers_back (formed : st.WellFormed = true) (entry : a'.entry = a.entry) (place : a'.place = a.place)
    (took : a'.took = a.took) (kept : SameOn Z a.store a'.store)
    (constants : ConstantsKept σ.toRelSetting a.store a'.store) (cover : CoversUnder σ st a' v)
    (placed : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → Z p.root) : CoversUnder σ st a v := by
  have placed' : ∀ r ∈ st.roots, ∀ p, a'.place r.1 = some p → Z p.root := by
    rw [place]
    exact placed
  have reads := cover_roots cover placed'
  obtain ⟨vt, vp, chooses, roots, facts⟩ := id cover
  refine ⟨vt.trans took, vp.trans place, chooses, fun r hr => ?_, ?_⟩
  · obtain ⟨p, at_, agree⟩ := roots r hr
    refine ⟨p, by rw [← place]; exact at_, ?_⟩
    rw [← entry]
    exact rootAgreement_untouched hr at_ (fun q mem => kept.get? q.path (reads q mem)) agree
  · exact factsHold_of_agreement formed (fun _ _ => rfl) (fun _ _ h => h)
      (by rw [entry]; exact fun _ _ _ _ => rfl) (fun x ty k h => (constants x ty k h).symm) facts

private theorem all_same {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self, all_same fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The versions follow the store as they did where what the state reads was
kept. -/
theorem versionsFollow_same (entry : a'.entry = a.entry) (place : a'.place = a.place)
    (kept : SameOn Z a.store a'.store) (cover : CoversUnder σ st a v)
    (placed : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → Z p.root) :
    versionsFollow σ st v a' = versionsFollow σ st v a := by
  have reads : ∀ q ∈ coverPlaces σ st v a, a'.store.get? q = a.store.get? q := fun q mem =>
    kept.get? q.path (cover_roots cover placed q mem)
  unfold versionsFollow
  dsimp only
  refine all_same fun r hr => ?_
  unfold rootFollows
  cases formal : st.formal? r.1 with
  | none =>
    have same : rootProblems σ st a' (evalAll σ v st) r.1 r.2 = rootProblems σ st a (evalAll σ v st) r.1 r.2 := by
      unfold rootProblems
      rw [place]
      cases at_ : a.place r.1 with
      | none => rfl
      | some p =>
        have mem : p ∈ coverPlaces σ st v a := by
          unfold coverPlaces
          exact List.mem_flatMap.2 ⟨r, hr, by simp [formal, at_]⟩
        simp only [placedRootProblems, formal, ordinaryRootProblems, reads p mem, entry]
    simp only [same]
  | some d =>
    dsimp only
    cases capture : contentIn (evalAll σ v st) d.capture with
    | none => rfl
    | some h =>
      have same : captureContents a'.store h = captureContents a.store h := by
        refine captureContents_agree h fun q hq => reads q ?_
        unfold coverPlaces
        exact List.mem_flatMap.2 ⟨r, hr, by simp [formal, capture, hq]⟩
      simp only [same]

end Reads

/-- What a state's point keeps of an arrival where the store is kept at the
roots its state is placed under: the later reading settles into the earlier,
with the same edges taken, and the versions follow the store still. -/
theorem arrival_kept {m m' : Machine SourcePt} {prior prior' : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {r : ArrivalRecord SourcePt} {Z : Root → Prop} {inputs : SValuation → Prop}
    (formed : ∀ state, R.stateAt src (SPt.of f.point) = some state → state.WellFormed = true)
    (before : recordOf R src (m :: prior) s f.readAct = some r)
    (after : recordOf R src (m' :: prior') s f.readAct = some r) (kept : SameOn Z m.store m'.store)
    (constants : ConstantsKept (R.setting src).toRelSetting m.store m'.store)
    (placed : ∀ state, R.stateAt src (SPt.of f.point) = some state →
      ∀ x ∈ state.roots, ∀ p, (R.reading src m prior s f).place x.1 = some p → Z p.root) :
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src m prior s f)
        (R.reading src m' prior' s f) ∧
      (R.reading src m' prior' s f).took = (R.reading src m prior s f).took ∧
      (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs →
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m' prior' s f)
          inputs) := by
  obtain ⟨entry, place, took⟩ := reading_same (R := R) (src := src) before after
  refine ⟨⟨entry, place, fun state at_ v _ cover => ?_⟩, took, fun follow state at_ v admitted cover => ?_⟩
  · exact untouched_of_kept (Z := Z) kept constants cover (placed state at_)
  · have cover' := covers_back (Z := Z) (formed state at_) entry place took kept constants cover (placed state at_)
    rw [versionsFollow_same (Z := Z) entry place kept cover' (placed state at_)]
    exact follow state at_ v admitted cover'

/-! ## The machines of an accepted program's execution -/

/-- A frame of a machine that lands is read in its own activation: no executed row
began an overlap site (`plainPoints`). -/
theorem read_own {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {s : StrandId} {st : Strand SourcePt}
    (found : m.strand? s = some st) {f : Frame SourcePt} (frame : f ∈ st.frames) : f.readAct = f.act :=
  plainPoints (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites (sitesFollow_of_formed h.contexts.sites)
    h.rows.texts h.rows.once h.reaches h.launchFree st (List.mem_of_find?_eq_some found) f frame

/-- Nor does a frame of such a machine stand at a point of a member. -/
theorem never_member {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {s : StrandId} {st : Strand SourcePt}
    (found : m.strand? s = some st) {f : Frame SourcePt} (frame : f ∈ st.frames) (at_ : MemberAt) :
    f.point.caller ≠ some (.member at_) := by
  have point := barePoints (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once h.reaches h.launchFree st
    (List.mem_of_find?_eq_some found) f frame
  intro member
  rcases point with plain | ⟨_, _, role, _⟩
  · rw [plain] at member
    cases member
  · rw [role] at member
    cases member

/-- `read_own` of the frame a strand executes a row of next. -/
theorem read_ready {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : f.readAct = f.act := by
  obtain ⟨_, st, found, _, _, _, callers, frames⟩ := ready
  exact read_own h found (by rw [frames]; exact List.mem_cons_self)

/-- The frame a strand would execute a row of next stands at a point without a
caller, or at one where a site would be launched: nothing is known of the row. -/
theorem ready_bare {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    (h : LandsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    RowReasons.Bare (R.code src) f.point := by
  obtain ⟨_, st, found, _, _, _, callers, frames⟩ := ready
  exact barePoints (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once h.reaches h.launchFree st
    (List.mem_of_find?_eq_some found) f (by rw [frames]; exact List.mem_cons_self)

/-- It is no member's call, whether or not it stands before a launch. -/
theorem ready_uncalled {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    (h : LandsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    f.point.callAct? = none := by
  rcases ready_bare h ready with plain | ⟨_, _, role, _⟩
  · simp only [SourcePt.callAct?, plain]
  · simp only [SourcePt.callAct?, role]

/-- The frame whose row a strand executed stands at a point without a caller. -/
theorem ready_plain {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : RunsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : f.point.caller = none := by
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := ready
  exact plainPoints_running (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once h.launchFree h.noLaunch (s := s) (st := st)
    ⟨h.reaches, live, found, pending, mode, rest⟩

/-- A frame that arrives stands at a point without a caller: the step to a launch
is no arrival (`Reader.Prepares`). -/
theorem arrives_plain {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {ms : List (Machine SourcePt)}
    (h : LandsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives ms s f) : f.point.caller = none := by
  obtain ⟨_, _, _, _, _, away⟩ := arrives
  rcases ready_bare h ready with plain | ⟨range, refs, role, _⟩
  · exact plain
  · exact absurd ⟨range, refs, none, role⟩ away

/-- No strand of `m` stands ready where a site would be launched. A machine whose
row was executed is one of these (`plainReady`). -/
def PlainReady (m : Machine SourcePt) : Prop := ∀ s f, Ready m s f → f.point.caller = none

theorem plainReady {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    (h : RunsAt w permits src env start received m) : PlainReady m := fun _ _ ready => ready_plain h ready

/-- Two machines of an execution hold the same at every named constant. -/
theorem constants_kept {τ : RelSetting} {m m' : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (reach' : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m') :
    ConstantsKept τ m.store m'.store :=
  fun x _ _ _ => ((reaches_keeps_constants reach).1 x).trans ((reaches_keeps_constants reach').1 x).symm

/-- A step preserving the readable roots and introducing no binding in the
activation being read preserves the arrival, including a saved caller's slots. -/
theorem others_kept_at (wf : ∀ p state, R.stateAt src p = some state → state.WellFormed = true)
    (validity : ReadsTrace (R.setting src) (R.history src)) {m m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: m0 :: before)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (same : m.strand? s = m0.strand? s)
    {Z : Root → Prop} (kept : SameOn Z m0.store m.store) (slotsAt : ∀ x, Z (.binding f.readAct x))
    (quiet : ∃ new : List Event, m.trace = m0.trace ++ new.toArray ∧ ∀ e ∈ new, Elsewhere f.readAct e)
    (placed : ∀ state, R.stateAt src (SPt.of f.point) = some state →
      ∀ x ∈ state.roots, ∀ p, (R.reading src m0 before s f).place x.1 = some p → Z p.root)
    (inputs : SValuation → Prop) :
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src m0 before s f)
        (R.reading src m (m0 :: before) s f) ∧
      R.ValidFrom src f.readAct (SPt.of f.point) (R.reading src m0 before s f) (R.reading src m (m0 :: before) s f) ∧
      (R.reading src m (m0 :: before) s f).took = (R.reading src m0 before s f).took ∧
      (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m0 before s f) inputs →
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m (m0 :: before) s f)
          inputs) ∧
      (R.SlotsHold src f (R.reading src m0 before s f) inputs →
        R.SlotsHold src f (R.reading src m (m0 :: before) s f) inputs) := by
  have both : (∃ from_, stepAt (R.started src start received) env m0 from_ = some m) ∧
      Execution (R.started src start received) env (m0 :: before) := ex
  obtain ⟨⟨from_, step⟩, earlier⟩ := both
  have reach' := execution_reaches ex _ _ (fromStart_last m (m0 :: before))
  have reach := execution_reaches earlier _ _ (fromStart_last m0 before)
  have ready0 : Ready m0 s f := ready_of_same (running_of_stepAt step) ready same
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (ready_recorded (R := R) (src := src) earlier ready0)
  obtain ⟨settles, took, follows⟩ := arrival_kept (Z := Z) (inputs := inputs)
    (fun state at_ => wf _ state at_) record
    ((recordOf_same ex same f.readAct).trans record) kept (constants_kept reach reach') placed
  refine ⟨settles, fun state _ x _ valid => ?_, took, follows, fun slots state at_ v admitted cover => ?_⟩
  rotate_left
  · obtain ⟨entry, place, _⟩ :=
      reading_same (R := R) (src := src) record ((recordOf_same ex same f.readAct).trans record)
    have cover0 := covers_back (Z := Z)
      (wf _ state at_) entry place took kept
      (constants_kept reach reach') cover (placed state at_)
    have held := slots state at_ v admitted cover0
    unfold slotsAgree at held ⊢
    dsimp only at held ⊢
    refine (all_same fun z _ => ?_).trans held
    obtain ⟨slot, _, _⟩ := z
    have stored : m.store.get? (Place.binding f.readAct slot) = m0.store.get? (Place.binding f.readAct slot) :=
      kept.get? [] (r := .binding f.readAct slot) (slotsAt slot)
    have now : (R.reading src m (m0 :: before) s f).store = m.store := rfl
    have then_ : (R.reading src m0 before s f).store = m0.store := rfl
    simp only [now, then_, stored]
  obtain ⟨new, trace, apart⟩ := quiet
  have valid : (R.setting src).refValid (R.history src m.trace) (.binding f.readAct x.1) = true := valid
  rw [(validity m.trace (.binding f.readAct x.1)).1] at valid
  show (R.setting src).refValid (R.history src m0.trace) (.binding f.readAct x.1) = true
  rw [(validity m0.trace (.binding f.readAct x.1)).1]
  have valid : refValid (m0.trace ++ new.toArray) (.binding f.readAct x.1) = true := by
    rw [← show m.trace = m0.trace ++ new.toArray from trace]
    exact valid
  exact (valid_since new _ (fun e he q ts b kind => apart e he q ts b kind x.1) valid).1

/-- What a step of another source leaves of a strand it did not move: each root
the strand can read, and records of no binding of its activation. -/
theorem others_since {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: m0 :: before)) {s : StrandId} {f : Frame SourcePt}
    {st : Strand SourcePt}
    (ready : Ready m s f) (same : m.strand? s = m0.strand? s) (found : m0.strand? s = some st) :
    SameOn (Readable id s st.holding) m0.store m.store ∧ (∀ x, Readable id s st.holding (.binding f.readAct x)) ∧
      ∃ new : List Event, m.trace = m0.trace ++ new.toArray ∧ ∀ e ∈ new, Elsewhere f.readAct e := by
  have both : (∃ from_, stepAt (R.started src start received) env m0 from_ = some m) ∧
      Execution (R.started src start received) env (m0 :: before) := ex
  obtain ⟨⟨from_, step⟩, earlier⟩ := both
  have reach := execution_reaches earlier _ _ (fromStart_last m0 before)
  have ready0 : Ready m0 s f := ready_of_same (running_of_stepAt step) ready same
  obtain ⟨live0, st', found', _, _, _, rest, frames⟩ := ready0
  have busy : st.frames ≠ [] := by
    rw [Option.some.inj (found.symm.trans found'), frames]
    exact List.cons_ne_nil _ _
  obtain ⟨_, owned, run, next⟩ := h.landed.back reach step
  have kept : SameOn (Readable id s st.holding) m0.store m.store :=
    unread_kept owned run next step ready.1 found same busy
  have own : f.act.1 = s := by
    refine (ExitHistory.frame_ids owned live0 (List.mem_of_find?_eq_some found') f ?_).trans
      (ExitOthers.strand_id found')
    rw [frames]
    exact List.mem_cons_self
  have other := (source_other (StrandSteps.steady reach) step ready.1 found same).1
  obtain ⟨new, trace, apart⟩ := source_elsewhere owned run next step other found busy
  have read : f.readAct.1 = s := by rw [read_ready h ready]; exact own
  exact ⟨kept, fun _ => read, new, trace, fun e he => apart e he f.readAct read⟩

end Others
end DescribeProof
end Kernel
