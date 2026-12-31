module

public import Whitefoot.DescribeProof.Runs

/-!
# A caller's arrival record while it waits for a call (part L8)

What an execution keeps of an activation's arrivals (`arrivalRecords`)
changes only as the activation arrives. So the record an activation has at any
machine is that of the last machine at which it executed a row next
(`left_from`): for a caller whose call has returned, the machine at which it
made the call, whatever the callee and other strands did since. Its next
arrival keeps the entry store, and the places of the states its atomic
statements opened but for those the row at that machine opens
(`record_after`); so where that row opens none, each root has at the arrival
after the call the place it had at the call (`places_kept`), a local
reference's referent and an open atomic statement's state among them.
`row_ran` gives the row the strand executed there. An activation that executed
a row next before the newest machine had a record (`record_of_ready`), and the
point it keeps is that of the machine the activation left last (`last_left`).
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

/-! ## The machines from the start -/

section Machines

variable {P : Type}

/-- The machine at an index from the start, with those before it. -/
theorem machine_at : ∀ (ms : List (Machine P)) (i : Nat) (n : Machine P), (fromStart ms)[i]? = some n →
    ∃ more before, ms = more ++ n :: before ∧ before.length = i
  | [], i, n, h => by simp [fromStart] at h
  | m :: rest, i, n, h => by
    have e : fromStart (m :: rest) = fromStart rest ++ [m] := by simp [fromStart]
    have len : (fromStart rest).length = rest.length := by simp [fromStart]
    rw [e, snoc_get, len] at h
    by_cases lt : i < rest.length
    · rw [ite_eq_left lt] at h
      obtain ⟨more, before, eq, size⟩ := machine_at rest i n h
      exact ⟨m :: more, before, by rw [eq]; rfl, size⟩
    · rw [ite_eq_right lt] at h
      by_cases last : i = rest.length
      · rw [ite_eq_left last] at h
        cases h
        exact ⟨[], rest, rfl, last.symm⟩
      · rw [ite_eq_right last] at h
        cases h

end Machines

/-! ## One record of the list -/

section Lists

variable {P : Type}

private theorem find_set_self (k : StrandId × ActId) (r : ArrivalRecord P) :
    ∀ w : ArrivalState P, w.any (fun e => e.1 == k) = true →
      (w.map fun e => if e.1 == k then (k, r) else e).find? (fun e => e.1 == k) = some (k, r)
  | [], h => by simp at h
  | e :: w, h => by
    rw [List.map_cons, List.find?_cons]
    cases he : (e.1 == k) with
    | true => simp only [↓reduceIte, beq_self_eq_true]
    | false =>
      have h' : w.any (fun e => e.1 == k) = true := by
        rw [List.any_cons, he, Bool.false_or] at h
        exact h
      simp only [Bool.false_eq_true, ↓reduceIte, he]
      exact find_set_self k r w h'

private theorem find_set_other {k k' : StrandId × ActId} (hk : k' ≠ k) (r : ArrivalRecord P) :
    ∀ w : ArrivalState P,
      (w.map fun e => if e.1 == k then (k, r) else e).find? (fun e => e.1 == k') = w.find? (fun e => e.1 == k')
  | [] => rfl
  | e :: w => by
    have ih := find_set_other hk r w
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    cases he : (e.1 == k) with
    | true =>
      have ek : e.1 = k := eq_of_beq he
      have n1 : (k == k') = false := beq_false_of_ne (Ne.symm hk)
      have n2 : (e.1 == k') = false := by rw [ek]; exact n1
      simp only [↓reduceIte, n1, n2]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]

theorem get_put_self (w : ArrivalState P) (s : StrandId) (act : ActId) (r : ArrivalRecord P) :
    (w.put (s, act) r).get (s, act) = some r := by
  unfold ArrivalState.put ArrivalState.get
  by_cases h : (w.any fun e => e.1 == (s, act)) = true
  · rw [ite_eq_left h, find_set_self (s, act) r w h]
    rfl
  · have none_ : w.find? (fun e => e.1 == (s, act)) = none :=
      List.find?_eq_none.mpr fun x hx hp => h (List.any_eq_true.mpr ⟨x, hx, hp⟩)
    rw [ite_eq_right h, List.find?_append, none_]
    simp

theorem get_put_other (w : ArrivalState P) {s s' : StrandId} {act act' : ActId} (r : ArrivalRecord P)
    (other : (s', act') ≠ (s, act)) : (w.put (s, act) r).get (s', act') = w.get (s', act') := by
  unfold ArrivalState.put ArrivalState.get
  by_cases h : (w.any fun e => e.1 == (s, act)) = true
  · rw [ite_eq_left h, find_set_other other r w]
  · have n1 : (((s, act) : StrandId × ActId) == (s', act')) = false := beq_false_of_ne (Ne.symm other)
    have none_ : ([((s, act), r)] : ArrivalState P).find? (fun e => e.1 == (s', act')) = none := by
      rw [List.find?_cons, List.find?_nil]
      simp only [n1]
    rw [ite_eq_right h, List.find?_append, none_, Option.or_none]

end Lists

/-! ## The arrivals of one step -/

section Steps

variable {P : Type} [BEq P] [PointReading P] {joinOf : P → Option String} {preds : P → List P}
  {opens : P → List (String × String)}

/-- The record an arrival gives its activation. -/
theorem step_get_self (w : ArrivalState P) (a : StepArrival P) (m : Machine P) :
    (arrivalStep joinOf preds opens w a m).get (a.strand, a.frame.readAct) =
      some (match w.get (a.strand, a.frame.readAct) with
        | none => { entry := m.store, last := a.frame.point, took := [], opened := [] }
        | some r =>
          { entry := r.entry, last := a.frame.point,
            took := match joinOf (joinPoint r.last a.frame.point) with
              | some j =>
                setTook r.took j ((preds (joinPoint r.last a.frame.point)).findIdx? (· == PointReading.statement r.last))
              | none => r.took,
            opened := openedAfter m.store a.frame.readAct (opens (PointReading.statement r.last)) r.opened }) := by
  unfold arrivalStep recordKey
  exact get_put_self _ _ _ _

theorem step_get_other (w : ArrivalState P) (a : StepArrival P) (m : Machine P) {s : StrandId} {act : ActId}
    (other : (s, act) ≠ (a.strand, a.frame.readAct)) :
    (arrivalStep joinOf preds opens w a m).get (s, act) = w.get (s, act) := by
  unfold arrivalStep recordKey
  exact get_put_other _ _ other

theorem into_get_other {m : Machine P} {s : StrandId} {act : ActId} :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), (∀ a ∈ as, (s, act) ≠ (a.strand, a.frame.readAct)) →
      (arrivalsInto joinOf preds opens w as m).get (s, act) = w.get (s, act)
  | [], _, _ => rfl
  | a :: as, w, h => by
    show (arrivalsInto joinOf preds opens (arrivalStep joinOf preds opens w a m) as m).get (s, act) = _
    rw [into_get_other as _ fun b hb => h b (List.mem_cons_of_mem _ hb)]
    exact step_get_other w a m (h a List.mem_cons_self)

/-- Of a step's arrivals, each in a strand of its own, one sets the record of
its activation. -/
theorem into_get_self {m : Machine P} {a : StepArrival P} :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), (as.map (·.strand)).Nodup → a ∈ as →
      (arrivalsInto joinOf preds opens w as m).get (a.strand, a.frame.readAct) =
        (arrivalStep joinOf preds opens w a m).get (a.strand, a.frame.readAct)
  | [], _, _, ha => by cases ha
  | b :: as, w, nd, ha => by
    rw [List.map_cons, List.nodup_cons] at nd
    show (arrivalsInto joinOf preds opens (arrivalStep joinOf preds opens w b m) as m).get (a.strand, a.frame.readAct) = _
    rcases List.mem_cons.mp ha with rfl | later
    · exact into_get_other as _ fun x hx e =>
        nd.1 (List.mem_map.mpr ⟨x, hx, (congrArg Prod.fst e).symm⟩)
    · have apart : (a.strand, a.frame.readAct) ≠ (b.strand, b.frame.readAct) := fun e =>
        nd.1 (List.mem_map.mpr ⟨a, later, congrArg Prod.fst e⟩)
      rw [into_get_self as _ nd.2 later, step_get_self, step_get_self, step_get_other w b m apart]

end Steps

section Strands

variable {P : Type}

private theorem filterMap_strands {g : Strand P → Option (StepArrival P)}
    (own : ∀ st a, g st = some a → a.strand = st.id) :
    ∀ l : List (Strand P), (l.map (·.id)).Nodup → ((l.filterMap g).map (·.strand)).Nodup
  | [], _ => List.nodup_nil
  | st :: l, nd => by
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := filterMap_strands own l nd.2
    cases hg : g st with
    | none =>
      rw [List.filterMap_cons_none hg]
      exact ih
    | some a =>
      rw [List.filterMap_cons_some hg, List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, ih⟩
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp mem
      obtain ⟨st', hst', gb⟩ := List.mem_filterMap.mp hb
      refine nd.1 (List.mem_map.mpr ⟨st', hst', ?_⟩)
      show st'.id = st.id
      rw [← own st' b gb, ← own st a hg]
      exact eb

theorem stepArrivals_strands {m m' : Machine P} (nd : (m'.strands.map (·.id)).Nodup) :
    ((stepArrivals m m').map (·.strand)).Nodup := by
  unfold stepArrivals
  split
  · exact List.nodup_nil
  · refine filterMap_strands (fun st a h => ?_) m'.strands nd
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)

theorem startArrivals_strands {m : Machine P} (nd : (m.strands.map (·.id)).Nodup) :
    ((startArrivals m).map (·.strand)).Nodup := by
  unfold startArrivals
  refine filterMap_strands (fun st a h => ?_) m.strands nd
  cases hf : st.frames.head? with
  | none => simp [hf] at h
  | some g =>
    simp [hf] at h
    rw [← h]

/-- A strand that arrives in a step does not keep its record. -/
theorem arrival_changes {m m' : Machine P} (nd : (m'.strands.map (·.id)).Nodup) {a : StepArrival P}
    (ha : a ∈ stepArrivals m m') : ¬ m'.strand? a.strand = m.strand? a.strand := by
  intro same
  unfold stepArrivals at ha
  split at ha
  · cases ha
  · obtain ⟨st', hst, e⟩ := List.mem_filterMap.mp ha
    have found : m'.strand? st'.id = some st' := strand?_of_nodup nd hst
    have id_ : a.strand = st'.id := by
      repeat' split at e
      all_goals first
        | (cases e; done)
        | (cases e; rfl)
    rw [id_, found] at same
    -- The strand is the one it was, so its count of steps is.
    have still : (st'.steps == st'.steps) = true := beq_self_eq_true _
    simp only [← same] at e
    repeat' split at e
    all_goals first
      | contradiction
      | (cases e; done)

end Strands

/-! ## The machine an activation left last -/

section Left

variable {C P : Type} [Code C P] [BEq P] [PointReading P] {c : C} {env : Env} {joinOf : P → Option String}
  {preds : P → List P} {opens : P → List (String × String)}

/-- The records after an execution's newest machine. -/
def recordsAt (joinOf : P → Option String) (preds : P → List P) (opens : P → List (String × String))
    (ms : List (Machine P)) : Option (ArrivalState P) :=
  (arrivalRecords joinOf preds opens (fromStart ms))[ms.length - 1]?

theorem recordsAt_one (m : Machine P) :
    recordsAt joinOf preds opens [m] = some (arrivalsInto joinOf preds opens [] (startArrivals m) m) :=
  arrivalRecords_zero (fromStart_last m [])

theorem recordsAt_cons {m m0 : Machine P} {before : List (Machine P)} {r : ArrivalState P}
    (h : recordsAt joinOf preds opens (m0 :: before) = some r) :
    recordsAt joinOf preds opens (m :: m0 :: before) = some (arrivalsInto joinOf preds opens r (stepArrivals m0 m) m) := by
  have len : (fromStart (m0 :: before)).length = before.length + 1 := by simp [fromStart]
  have h0 : (fromStart (m :: m0 :: before))[before.length]? = some m0 := by
    rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
    exact fromStart_last m0 before
  have h1 : (fromStart (m :: m0 :: before))[before.length + 1]? = some m := fromStart_last m (m0 :: before)
  have hr : (arrivalRecords joinOf preds opens (fromStart (m :: m0 :: before)))[before.length]? = some r := by
    rw [fromStart_cons, arrivalRecords_append (fromStart (m0 :: before)) [m] before.length
      (by rw [len]; exact Nat.lt_succ_self _)]
    exact h
  exact arrivalRecords_succ h0 h1 hr

theorem recordsAt_some : ∀ (before : List (Machine P)) (m : Machine P),
    ∃ r, recordsAt joinOf preds opens (m :: before) = some r
  | [], m => ⟨_, recordsAt_one m⟩
  | m0 :: before, m => by
    obtain ⟨r, h⟩ := recordsAt_some before m0
    exact ⟨_, recordsAt_cons h⟩

omit [BEq P] [PointReading P] in
theorem execution_tail {m m0 : Machine P} {before : List (Machine P)} (ex : Execution c env (m :: m0 :: before)) :
    (∃ from_, stepAt c env m0 from_ = some m) ∧ Execution c env (m0 :: before) := ex

omit [BEq P] [PointReading P] in
theorem newest_reached {m : Machine P} {before : List (Machine P)} (ex : Execution c env (m :: before)) :
    Reaches c env (Machine.start c) m :=
  execution_reaches ex _ _ (fromStart_last m before)

omit [Code C P] [BEq P] [PointReading P] in
/-- A strand of a machine has one running frame. -/
theorem ready_frame {m : Machine P} {s : StrandId} {f g : Frame P} (hf : Ready m s f) (hg : Ready m s g) : f = g := by
  obtain ⟨_, st, hs, _, _, _, rest, e⟩ := hf
  obtain ⟨_, st', hs', _, _, _, rest', e'⟩ := hg
  have eq : st = st' := Option.some.inj (hs.symm.trans hs')
  subst eq
  exact (List.cons.inj (e.symm.trans e')).1

/-- The machine `made`, with `earlier` before it, is the last of `ms` at which
strand `s` executes a row of activation `act` next. -/
def LeftFrom (ms : List (Machine P)) (s : StrandId) (act : ActId) (made : Machine P) (earlier : List (Machine P))
    (f : Frame P) : Prop :=
  (made :: earlier) <:+ ms ∧ Ready made s f ∧ f.readAct = act ∧
    ∀ n later, (n :: later) <:+ ms → earlier.length < later.length → ∀ g, g.readAct = act → ¬ Ready n s g

/-- The record of an activation is the one it had at the last machine at which
it executed a row next, whose point the record keeps. -/
theorem left_from : ∀ (before : List (Machine P)) (m : Machine P), Execution c env (m :: before) →
    ∀ s act r, (recordsAt joinOf preds opens (m :: before)).bind (·.get (s, act)) = some r →
      ∃ made earlier f, LeftFrom (m :: before) s act made earlier f ∧ f.point = r.last ∧
        (recordsAt joinOf preds opens (made :: earlier)).bind (·.get (s, act)) = some r := by
  intro before
  induction before with
  | nil =>
    intro m ex s act r h
    have start : m = Machine.start c := ex
    have nd := strandIds_nodup (newest_reached ex)
    have h' := h
    rw [recordsAt_one, Option.bind_some] at h'
    by_cases arr : ∃ a ∈ startArrivals m, (s, act) = (a.strand, a.frame.readAct)
    · obtain ⟨a, ha, e⟩ := arr
      injection e with es ea
      have ready : Ready m a.strand a.frame := by
        rw [start] at ha ⊢
        exact ready_start c env ha
      have get := into_get_self (joinOf := joinOf) (preds := preds) (opens := opens) (m := m) _ []
        (startArrivals_strands nd) ha
      rw [step_get_self] at get
      rw [es, ea] at h'
      rw [h'] at get
      refine ⟨m, [], a.frame, ⟨List.suffix_refl _, by rw [es]; exact ready, ea.symm, ?_⟩, ?_, h⟩
      · intro n later sub lt
        have := sub.length_le
        simp only [List.length_cons, List.length_nil] at this lt
        omega
      · have get := Option.some.inj get
        rw [get]
        rfl
    · rw [into_get_other _ [] fun a ha e => arr ⟨a, ha, e⟩] at h'
      exact absurd h' (by simp [ArrivalState.get])
  | cons m0 before ih =>
    intro m ex s act r h
    obtain ⟨⟨from_, step⟩, earlier_⟩ := execution_tail ex
    have reach := newest_reached ex
    have nd := strandIds_nodup reach
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := joinOf) (preds := preds) (opens := opens) before m0
    have h' := h
    rw [recordsAt_cons hw, Option.bind_some] at h'
    by_cases arr : ∃ a ∈ stepArrivals m0 m, (s, act) = (a.strand, a.frame.readAct)
    · obtain ⟨a, ha, e⟩ := arr
      injection e with es ea
      have ready : Ready m a.strand a.frame := by
        obtain ⟨hend, st', hst, hid, hc, hp, hmode, rest, hf⟩ := mem_stepArrivals ha
        rw [← hid]
        exact ready_of_mem nd hst hend hc hp hmode hf
      have get := into_get_self (joinOf := joinOf) (preds := preds) (opens := opens) (m := m) _ w
        (stepArrivals_strands nd) ha
      rw [step_get_self] at get
      rw [es, ea] at h'
      rw [h'] at get
      refine ⟨m, m0 :: before, a.frame, ⟨List.suffix_refl _, by rw [es]; exact ready, ea.symm, ?_⟩, ?_, h⟩
      · intro n later sub lt
        have := sub.length_le
        simp only [List.length_cons] at this lt
        omega
      · have get := Option.some.inj get
        rw [get]
        split <;> rfl
    · have kept := into_get_other (joinOf := joinOf) (preds := preds) (opens := opens) (m := m) (s := s) (act := act)
        _ w fun a ha e => arr ⟨a, ha, e⟩
      rw [kept] at h'
      have h0 : (recordsAt joinOf preds opens (m0 :: before)).bind (·.get (s, act)) = some r := by
        rw [hw, Option.bind_some]
        exact h'
      obtain ⟨made, earlier, f, ⟨sub, ready, act_, last⟩, point, record⟩ := ih m0 earlier_ s act r h0
      by_cases here : ∃ g, g.readAct = act ∧ Ready m s g
      · obtain ⟨g, ga, rg⟩ := here
        have same : m.strand? s = m0.strand? s := by
          by_cases same : m.strand? s = m0.strand? s
          · exact same
          · obtain ⟨a, ha, as_, af⟩ := stepArrives (newest_reached earlier_) step rg same
            exact (arr ⟨a, ha, by rw [as_, af, ga]⟩).elim
        have rg0 : Ready m0 s g := ready_of_same (running_of_stepAt step) rg same
        have long : ¬ earlier.length < before.length := fun lt =>
          last m0 before (List.suffix_refl _) lt g ga rg0
        have whole : made :: earlier = m0 :: before := by
          refine sub.eq_of_length ?_
          have := sub.length_le
          simp only [List.length_cons] at this ⊢
          omega
        injection whole with em ee
        subst em ee
        have fg := ready_frame ready rg0
        subst fg
        refine ⟨m, made :: earlier, f, ⟨List.suffix_refl _, rg, act_, ?_⟩, point, h⟩
        intro n later sub' lt
        have := sub'.length_le
        simp only [List.length_cons] at this lt
        omega
      · refine ⟨made, earlier, f, ⟨sub.trans (List.suffix_cons _ _), ready, act_, ?_⟩, point, record⟩
        intro n later sub' lt g ga rn
        rcases List.suffix_cons_iff.mp sub' with eq | shorter
        · injection eq with en _
          subst en
          exact here ⟨g, ga, rn⟩
        · exact last n later shorter lt g ga rn

/-- An activation that executes a row next at a machine of the execution has a
record in the newest. -/
theorem record_of_ready : ∀ (before : List (Machine P)) (m : Machine P), Execution c env (m :: before) →
    ∀ n later s g, (n :: later) <:+ (m :: before) → Ready n s g →
      ∃ r, (recordsAt joinOf preds opens (m :: before)).bind (·.get (s, g.readAct)) = some r := by
  intro before
  induction before with
  | nil =>
    intro m ex n later s g sub ready
    have start : m = Machine.start c := ex
    have nd := strandIds_nodup (newest_reached ex)
    have en : n = m := by
      rcases List.suffix_cons_iff.mp sub with eq | shorter
      · injection eq
      · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
    subst en
    obtain ⟨_, st, hs, _, _, _, rest, hf⟩ := ready
    obtain ⟨a, ha, rfl, rfl⟩ := startArrivals_of hs hf
    rw [recordsAt_one, Option.bind_some, into_get_self _ [] (startArrivals_strands nd) ha, step_get_self]
    exact ⟨_, rfl⟩
  | cons m0 before ih =>
    intro m ex n later s g sub ready
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have nd := strandIds_nodup (newest_reached ex)
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := joinOf) (preds := preds) (opens := opens) before m0
    rw [recordsAt_cons hw, Option.bind_some]
    by_cases arr : ∃ a ∈ stepArrivals m0 m, (s, g.readAct) = (a.strand, a.frame.readAct)
    · obtain ⟨a, ha, e⟩ := arr
      injection e with es ea
      rw [es, ea, into_get_self _ w (stepArrivals_strands nd) ha, step_get_self]
      exact ⟨_, rfl⟩
    · rw [into_get_other _ w fun a ha e => arr ⟨a, ha, e⟩]
      have h0 : ∃ r, (recordsAt joinOf preds opens (m0 :: before)).bind (·.get (s, g.readAct)) = some r := by
        rcases List.suffix_cons_iff.mp sub with eq | shorter
        · injection eq with en _
          subst en
          have same : n.strand? s = m0.strand? s := by
            by_cases same : n.strand? s = m0.strand? s
            · exact same
            · obtain ⟨a, ha, as_, af⟩ := stepArrives (newest_reached earlier) step ready same
              exact (arr ⟨a, ha, by rw [as_, af]⟩).elim
          exact ih m0 earlier m0 before s g (List.suffix_refl _) (ready_of_same (running_of_stepAt step) ready same)
        · exact ih m0 earlier n later s g shorter ready
      rw [hw, Option.bind_some] at h0
      exact h0

/-- What an arrival after the first keeps of its activation's record: the
entry store, and the places its atomic statements gave the states they
opened, but for those the row it left by opens. -/
theorem record_after {m : Machine P} {prior : List (Machine P)} (ex : Execution c env (m :: prior)) {s : StrandId}
    {f : Frame P} (arrives : ∃ a ∈ arrivalsAt (fromStart (m :: prior)) prior.length, a.strand = s ∧ a.frame = f)
    {r : ArrivalRecord P} (h : (recordsAt joinOf preds opens prior).bind (·.get (s, f.readAct)) = some r) :
    ∃ r', (recordsAt joinOf preds opens (m :: prior)).bind (·.get (s, f.readAct)) = some r' ∧ r'.entry = r.entry ∧
      r'.opened = openedAfter m.store f.readAct (opens (PointReading.statement r.last)) r.opened := by
  cases prior with
  | nil => simp [recordsAt, arrivalRecords, fromStart] at h
  | cons m0 before =>
    have nd := strandIds_nodup (newest_reached ex)
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := joinOf) (preds := preds) (opens := opens) before m0
    rw [hw, Option.bind_some] at h
    obtain ⟨a, ha, rfl, rfl⟩ := arrives
    have len : (fromStart (m0 :: before)).length = before.length + 1 := by simp [fromStart]
    have h0 : (fromStart (m :: m0 :: before))[before.length]? = some m0 := by
      rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
      exact fromStart_last m0 before
    have h1 : (fromStart (m :: m0 :: before))[before.length + 1]? = some m := fromStart_last m (m0 :: before)
    have ha : a ∈ stepArrivals m0 m := by
      have e := arrivalsAt_succ h0 h1
      rw [← e]
      exact ha
    rw [recordsAt_cons hw, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) ha, step_get_self, h]
    exact ⟨_, rfl, rfl, rfl⟩

omit [BEq P] [PointReading P] in
private theorem rowStep_ran {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {es : List Effect} (frames : st.frames = f :: callers) (row : rowStep c env m st = .next n es) :
    ∃ store events ctl, execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl := by
  unfold rowStep at row
  rw [frames] at row
  cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | ok store events ctl => exact ⟨store, events, ctl, rfl⟩
  | stuck why =>
    simp only [hr] at row
    cases row

omit [BEq P] [PointReading P] in
/-- The row a ready strand executed, where a machine after it does not keep
the strand's record. -/
theorem row_ran {m m' : Machine P} {s : StrandId} {f : Frame P} {st : Strand P} {from_ : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m from_ = some m') (live : m'.ended = none)
    (ready : Ready m s f) (running : m.strand? s = some st) (changed : ¬ m'.strand? s = m.strand? s) :
    ∃ store events ctl, execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl := by
  obtain ⟨hend, st', hs', hc, hp, hm, callers, hf⟩ := ready
  have eq : st' = st := Option.some.inj (hs'.symm.trans running)
  subst eq
  have own : from_.concerns = s := by
    by_cases own : from_.concerns = s
    · exact own
    · have := ((frameRecords C P c env m m' from_ reach step).1 s (Ne.symm own) changed).1
      rw [running] at this
      cases this
  cases from_ with
  | host t =>
    have ts : t = s := own
    subst ts
    simp only [stepAt] at step
    split at step
    · simp [produceStep, running, hm] at step
    · cases step
  | terminate =>
    have e := terminate_ended step
    rw [live] at e
    cases e
  | strand t =>
    have ts : t = s := own
    subst ts
    have taken : stepBy c env m t = some m' := step
    obtain ⟨n, es, next⟩ := stepBy_next taken
    obtain ⟨_, _, room⟩ := stepStrand_next_shape next
    have row : rowStep c env m { st' with steps := st'.steps + 1 } = .next n es := by
      simpa only [stepStrand, hend, running, hc, room, Bool.false_eq_true, ↓reduceIte, hp, hm] using next
    exact rowStep_ran (st := { st' with steps := st'.steps + 1 }) hf row

omit [BEq P] [PointReading P] in
/-- The machine after an earlier one of an execution, which steps to it. -/
theorem next_machine : ∀ (ms : List (Machine P)) (made : Machine P) (earlier : List (Machine P)),
    Execution c env ms → (made :: earlier) <:+ ms → earlier.length + 1 < ms.length →
      ∃ n, (n :: made :: earlier) <:+ ms ∧ ∃ from_, stepAt c env made from_ = some n
  | [], _, _, ex, _, _ => (ex : False).elim
  | [_], _, _, _, _, lt => by simp at lt
  | m :: m0 :: before, made, earlier, ex, sub, lt => by
    obtain ⟨step, later⟩ := execution_tail ex
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · have size := congrArg List.length eq
      simp only [List.length_cons] at size lt
      omega
    · by_cases last : earlier.length + 1 < (m0 :: before).length
      · obtain ⟨n, sub', hn⟩ := next_machine (m0 :: before) made earlier later shorter last
        exact ⟨n, sub'.trans (List.suffix_cons _ _), hn⟩
      · have whole : made :: earlier = m0 :: before := by
          refine shorter.eq_of_length ?_
          have := shorter.length_le
          simp only [List.length_cons] at this last ⊢
          omega
        injection whole with em ee
        subst em ee
        exact ⟨m, List.suffix_refl _, step⟩

omit [BEq P] [PointReading P] in
/-- An execution up to an earlier machine of one is an execution. -/
theorem execution_suffix : ∀ (ms : List (Machine P)) (n : Machine P) (later : List (Machine P)),
    Execution c env ms → (n :: later) <:+ ms → Execution c env (n :: later)
  | [], _, _, ex, _ => (ex : False).elim
  | [m], n, later, ex, sub => by
    have e : n :: later = [m] := by
      refine sub.eq_of_length ?_
      have := sub.length_le
      simp only [List.length_cons, List.length_nil] at this ⊢
      omega
    rw [e]
    exact ex
  | m :: m0 :: before, n, later, ex, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [eq]
      exact ex
    · exact execution_suffix (m0 :: before) n later (execution_tail ex).2 shorter

omit [BEq P] in
/-- The machine after `made`, by which an activation left its point, does not
keep the strand's record, where the strand arrives in the newest machine. -/
theorem left_changed {m : Machine P} {prior : List (Machine P)} (ex : Execution c env (m :: prior)) {s : StrandId}
    {act : ActId} {made : Machine P} {earlier : List (Machine P)} {f g : Frame P}
    (left : LeftFrom prior s act made earlier g)
    (arrives : ∃ a ∈ arrivalsAt (fromStart (m :: prior)) prior.length, a.strand = s ∧ a.frame = f)
    (live : m.ended = none) :
    ∃ n from_, (n :: made :: earlier) <:+ (m :: prior) ∧ stepAt c env made from_ = some n ∧ n.ended = none ∧
      ¬ n.strand? s = made.strand? s := by
  obtain ⟨sub, ready, act_, last⟩ := left
  have size : earlier.length + 1 < (m :: prior).length := by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega
  obtain ⟨n, sub', from_, step⟩ := next_machine (m :: prior) made earlier ex (sub.trans (List.suffix_cons _ _)) size
  have exn := execution_suffix (m :: prior) n (made :: earlier) ex sub'
  rcases List.suffix_cons_iff.mp sub' with eq | shorter
  · injection eq with en ep
    subst en ep
    have ha := arrives
    obtain ⟨a, ha, as_, _⟩ := ha
    have h0 : (fromStart (n :: made :: earlier))[earlier.length]? = some made := by
      have len : (fromStart (made :: earlier)).length = earlier.length + 1 := by simp [fromStart]
      rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
      exact fromStart_last made earlier
    have h1 : (fromStart (n :: made :: earlier))[earlier.length + 1]? = some n := fromStart_last n (made :: earlier)
    have ha : a ∈ stepArrivals made n := by
      rw [← arrivalsAt_succ h0 h1]
      exact ha
    have changed := arrival_changes (strandIds_nodup (newest_reached exn)) ha
    rw [as_] at changed
    exact ⟨n, from_, sub', step, live, changed⟩
  · have after : n.ended = none := by
      have size' : (made :: earlier).length + 1 < (m :: prior).length := by
        have := shorter.length_le
        simp only [List.length_cons] at this ⊢
        omega
      obtain ⟨_, _, _, step'⟩ := next_machine (m :: prior) n (made :: earlier) ex sub' size'
      exact running_of_stepAt step'
    refine ⟨n, from_, sub', step, after, fun same => ?_⟩
    have keeps : Ready n s g := by
      obtain ⟨_, st', hs, rest⟩ := ready
      exact ⟨after, st', by rw [same]; exact hs, rest⟩
    exact last n (made :: earlier) shorter (Nat.lt_succ_self _) g act_ keeps

omit [BEq P] in
/-- The row by which an activation left the machine `made`, where the strand
arrives in the newest machine. -/
theorem left_row {m : Machine P} {prior : List (Machine P)} (ex : Execution c env (m :: prior)) {s : StrandId}
    {act : ActId} {made : Machine P} {earlier : List (Machine P)} {f g : Frame P}
    (left : LeftFrom prior s act made earlier g)
    (arrives : ∃ a ∈ arrivalsAt (fromStart (m :: prior)) prior.length, a.strand = s ∧ a.frame = f)
    (live : m.ended = none) {st : Strand P} (running : made.strand? s = some st) :
    ∃ store events ctl, execRow st.reach (Code.rowAt c g.point g.act) made.store [] = .ok store events ctl := by
  obtain ⟨n, from_, _, step, after, changed⟩ := left_changed ex left arrives live
  exact row_ran (newest_reached (execution_suffix (m :: prior) made earlier ex
    (left.1.trans (List.suffix_cons _ _)))) step after left.2.1 running changed

end Left

/-! ## The places of the caller's roots -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- What `Reader.Arrives` says of the arrival, without that it begins no
overlap site. -/
theorem arrives_any {ms : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} (h : Reader.Arrives ms s f) :
    ∃ a ∈ arrivalsAt (fromStart ms) (ms.length - 1), a.strand = s ∧ a.frame = f := by
  obtain ⟨a, ha, strand, frame, _⟩ := h
  exact ⟨a, ha, strand, frame⟩

/-- Each root of an activation has at its arrival in the newest machine the
place it had at the machine it left last, where the row there opens no atomic
statement's state. -/
theorem places_kept {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f g : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) {p : SourcePt} (point : R.lastPoint src prior s f = some p)
    (closed : (R.symbolic src).opens (PointReading.statement p) = []) :
    ∀ made earlier, LeftFrom prior s f.readAct made earlier g →
      (∀ r, ((R.recordsOf src prior).bind (·.get (s, f.readAct))) = some r →
        ((R.recordsOf src (made :: earlier)).bind (·.get (s, f.readAct))) = some r) →
      (R.reading src m prior s f).place = (R.reading src made earlier s g).place ∧
        (R.reading src m prior s f).entry = (R.reading src made earlier s g).entry := by
  intro made earlier left same
  unfold Reader.lastPoint at point
  split at point
  · cases point
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp point
    obtain ⟨r', hr', entry, opened⟩ := record_after (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) ex (arrives_any arrives) hr
    have before := same r hr
    have ga : g.readAct = f.readAct := left.2.2.1
    have here : (R.recordsOf src (m :: prior)).bind (·.get (s, f.readAct)) = some r' := hr'
    rw [closed] at opened
    have opened : r'.opened = r.opened := opened
    unfold Reader.reading arrivalRead recordKey
    simp only [ga, here, before, Option.map_some, Option.getD_some, entry, opened, and_self]

/-- An activation that executed a row next at a machine before the newest had
arrived before it. -/
theorem arrived_before {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {n : Machine SourcePt} {later : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} (sub : (n :: later) <:+ prior) (ready : Ready n s g) (own : g.readAct = f.readAct) :
    R.lastPoint src prior s f ≠ none := by
  cases prior with
  | nil => exact absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)
  | cons m0 before =>
    obtain ⟨r, hr⟩ := record_of_ready (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m0 (execution_tail ex).2 n later s g sub ready
    have hr : (R.recordsOf src (m0 :: before)).bind (·.get (s, f.readAct)) = some r := own ▸ hr
    simp only [Reader.lastPoint, recordKey, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hr, Option.map_some, ne_eq,
      reduceCtorEq, not_false_eq_true]

/-- The point an activation arrived at last is that of the machine it left
last. -/
theorem last_left {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} {p : SourcePt}
    (point : R.lastPoint src prior s f = some p) :
    ∃ made earlier g, LeftFrom prior s f.readAct made earlier g ∧ g.point = p := by
  unfold Reader.lastPoint at point
  split at point
  · cases point
  · obtain ⟨r, record, last⟩ := Option.map_eq_some_iff.mp point
    cases prior with
    | nil => simp [Reader.recordsOf, arrivalRecords, fromStart] at record
    | cons m0 before =>
      obtain ⟨made, earlier, g, left, gp, _⟩ :=
        left_from (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
          (opens := (R.symbolic src).opens) before m0 (execution_tail ex).2 s f.readAct r record
      exact ⟨made, earlier, g, left, gp.trans last⟩

/-- The record of an activation's first arrival: no edge is taken and no state
is opened. -/
theorem first_record {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) (first : R.lastPoint src prior s f = none) :
    ∃ r, (R.recordsOf src (m :: prior)).bind (·.get (s, f.readAct)) = some r ∧ r.opened = [] ∧ r.took = [] ∧
      r.entry = m.store := by
  have nd := strandIds_nodup (newest_reached ex)
  obtain ⟨a, ha, rfl, rfl, _⟩ := arrives
  cases prior with
  | nil =>
    have ha : a ∈ startArrivals m := by
      rw [← arrivalsAt_zero (fromStart_last m [])]
      exact ha
    have e : R.recordsOf src [m] = _ := recordsAt_one (joinOf := (R.symbolic src).joinOf)
      (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) m
    rw [e, Option.bind_some, into_get_self _ [] (startArrivals_strands nd) ha, step_get_self]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | cons m0 before =>
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m0
    have none_ : w.get (a.strand, a.frame.readAct) = none := by
      have hw' : R.recordsOf src (m0 :: before) = some w := hw
      simp only [Reader.lastPoint, recordKey, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hw', Option.bind_some,
        Option.map_eq_none_iff] at first
      exact first
    have len : (fromStart (m0 :: before)).length = before.length + 1 := by simp [fromStart]
    have h0 : (fromStart (m :: m0 :: before))[before.length]? = some m0 := by
      rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
      exact fromStart_last m0 before
    have h1 : (fromStart (m :: m0 :: before))[before.length + 1]? = some m := fromStart_last m (m0 :: before)
    have ha : a ∈ stepArrivals m0 m := by
      rw [← arrivalsAt_succ h0 h1]
      exact ha
    have e : R.recordsOf src (m :: m0 :: before) = _ := recordsAt_cons (m := m) hw
    rw [e, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) ha, step_get_self, none_]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The first arrival of an activation reads its entry. -/
theorem first_reading {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) (first : R.lastPoint src prior s f = none) :
    R.AtMachine src (m :: prior) f.readAct (R.reading src m prior s f) := by
  obtain ⟨r, hr, none_, _⟩ := first_record ex arrives first
  refine ⟨m, List.mem_cons_self, rfl, rfl, ?_⟩
  unfold Reader.reading arrivalRead recordKey
  simp only [hr, Option.map_some, Option.getD_some, none_]

/-- The first arrival of an activation took no edge, and none was recorded
before it. -/
theorem first_took {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) (first : R.lastPoint src prior s f = none) :
    (R.reading src m prior s f).took = R.tookBefore src prior s f.readAct := by
  obtain ⟨r, hr, _, none_, _⟩ := first_record ex arrives first
  have before : (R.recordsOf src prior).bind (·.get (s, f.readAct)) = none := by
    cases prior with
    | nil => simp [Reader.recordsOf, arrivalRecords, fromStart]
    | cons m0 before =>
      simp only [Reader.lastPoint, recordKey, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at first
      exact first
  funext j
  show ((R.recordsOf src (m :: prior)).bind (·.get (s, f.readAct))).bind (·.took.lookup j) =
    ((R.recordsOf src prior).bind (·.get (s, f.readAct))).bind (·.took.lookup j)
  simp only [hr, before, none_, Option.bind_some, Option.bind_none, List.lookup_nil]

/-- What the joins took at the machine an activation left last is what its
record holds before the step to its next arrival. -/
theorem took_left {made : Machine SourcePt} {earlier prior : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} (own : g.readAct = f.readAct) {r : ArrivalRecord SourcePt}
    (record : (R.recordsOf src prior).bind (·.get (s, f.readAct)) = some r)
    (same : (R.recordsOf src (made :: earlier)).bind (·.get (s, f.readAct)) = some r) :
    (R.reading src made earlier s g).took = R.tookBefore src prior s f.readAct := by
  funext j
  show ((R.recordsOf src (made :: earlier)).bind (·.get (s, g.readAct))).bind (·.took.lookup j) =
    ((R.recordsOf src prior).bind (·.get (s, f.readAct))).bind (·.took.lookup j)
  rw [own, same, record]

end DescribeProof

end Kernel
