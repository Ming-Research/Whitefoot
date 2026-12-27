import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.EntrySteps
import Whitefoot.DescribeProof.Others
import Whitefoot.OwnProofs.BegunFrames

/-!
# The entry store of an activation holds no reference into it (part L8)

The record of an activation keeps the store of its first arrival
(`entry_kept`), which is the machine's at the step that begins it: no row of
the run ends in a self-tail transfer (`NoTransfer`), after which the strand
first makes the releases of the activation replaced. No binding
of the activation holds a reference into the activation there
(`BegunFrames.begun_outside`), so the places its reference parameters refer to
are in none of its own bindings. `frames_recorded` says so of each activation
that has a frame.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.EntryRecords

open Others

/-- The references the bindings of an activation hold in a store refer to
places outside it, and so do the places they select by. -/
def OutsideRefs (s : Store) (a : ActId) : Prop :=
  ∀ x v ts, s.root? (.binding a x) = some v → v.targets = some ts →
    ts.all (outsideAct a) = true ∧ v.support.places.all (outsideAct a) = true

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- No row of the machines of `prior` ends in a self-tail transfer, as
`EntryRows.never_tails` says of the machines described. -/
def NoTransfer (R : Reader) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ n later, (n :: later) <:+ prior → ∀ {s st f callers store events entry args rel},
    ¬ RanRow (R.started src start received) n s st f callers store events (.tail entry args rel)

/-! ## The entry store of a record -/

/-- A step keeps the entry store of each record. -/
theorem entry_kept {m m0 : Machine SourcePt} {before : List (Machine SourcePt)} {s : StrandId} {act : ActId}
    {r : ArrivalRecord SourcePt} (ex : Execution (R.started src start received) env (m :: m0 :: before))
    (h : recordOf R src (m0 :: before) s act = some r) :
    ∃ r', recordOf R src (m :: m0 :: before) s act = some r' ∧ r'.entry = r.entry := by
  have nd := strandIds_nodup (newest_reached ex)
  obtain ⟨u, records⟩ := recordsOf_some (R := R) (src := src) m0 before
  unfold recordOf at h ⊢
  rw [records, Option.bind_some] at h
  rw [recordsOf_cons, records, Option.map_some, Option.bind_some]
  by_cases arr : ∃ a ∈ stepArrivals m0 m, (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨a, ha, e⟩ := arr
    injection e with es ea
    subst es ea
    rw [into_get_self _ u (stepArrivals_strands nd) ha, step_get_self, h]
    exact ⟨_, rfl, rfl⟩
  · rw [into_get_other _ u fun a ha e => arr ⟨a, ha, e⟩]
    exact ⟨r, h, rfl⟩

/-- An activation that had no record and executes a row next has the machine's
store as its entry store. -/
theorem entry_first {m m0 : Machine SourcePt} {before : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (ex : Execution (R.started src start received) env (m :: m0 :: before)) (h : recordOf R src (m0 :: before) s f.readAct = none)
    (ready : Ready m s f) :
    ∃ r, recordOf R src (m :: m0 :: before) s f.readAct = some r ∧ r.entry = m.store := by
  have nd := strandIds_nodup (newest_reached ex)
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (ready_recorded (R := R) (src := src) ex ready)
  refine ⟨r, record, ?_⟩
  obtain ⟨u, records⟩ := recordsOf_some (R := R) (src := src) m0 before
  unfold recordOf at h record
  rw [records, Option.bind_some] at h
  rw [recordsOf_cons, records, Option.map_some, Option.bind_some] at record
  by_cases arr : ∃ a ∈ stepArrivals m0 m, (s, f.readAct) = (a.strand, a.frame.readAct)
  · obtain ⟨a, ha, e⟩ := arr
    rw [e] at h record
    rw [into_get_self _ u (stepArrivals_strands nd) ha, step_get_self, h] at record
    exact (congrArg ArrivalRecord.entry (Option.some.inj record)).symm
  · rw [into_get_other _ u fun a ha e => arr ⟨a, ha, e⟩, h] at record
    cases record

/-- At the start each record has the start's store as its entry store. -/
theorem entry_start {m : Machine SourcePt} {s : StrandId} {act : ActId} {r : ArrivalRecord SourcePt}
    (ex : Execution (R.started src start received) env [m]) (h : recordOf R src [m] s act = some r) : r.entry = m.store := by
  have nd := strandIds_nodup (newest_reached ex)
  have at_ : R.recordsOf src [m] = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
      (R.symbolic src).opens [] (startArrivals m) m) := recordsAt_one m
  unfold recordOf at h
  rw [at_, Option.bind_some] at h
  by_cases arr : ∃ a ∈ startArrivals m, (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨a, ha, e⟩ := arr
    rw [e, into_get_self _ [] (startArrivals_strands nd) ha, step_get_self] at h
    exact (congrArg ArrivalRecord.entry (Option.some.inj h)).symm
  · rw [into_get_other _ [] fun a ha e => arr ⟨a, ha, e⟩] at h
    cases h

/-! ## An activation with a record is one the counts numbered -/

theorem numbered_later {C P : Type} [Code C P] {c : C} {act : ActId} :
    ∀ (before : List (Machine P)) (m n : Machine P) (later : List (Machine P)), Execution c env (m :: before) →
      (n :: later) <:+ (m :: before) → FrameStep.Allocated n act → FrameStep.Allocated m act
  | [], m, n, later, _, sub, h => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with en _
      rw [← en]
      exact h
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | m0 :: before, m, n, later, ex, sub, h => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with en _
      rw [← en]
      exact h
    · obtain ⟨⟨_, step⟩, earlier⟩ := execution_tail ex
      have old := numbered_later before m0 n later earlier shorter h
      have grow := (FrameStep.stepAt_rel (FrameStep.inv_reaches (newest_reached earlier) (FrameStep.inv_start c))
        step).grow
      exact ⟨Nat.lt_of_lt_of_le old.1 (grow act.1).1, FrameStep.reservedGrow old.2 fun y => (grow y).2⟩

theorem recorded_numbered {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {before : List (Machine SourcePt)} {s : StrandId}
    {act : ActId} {r : ArrivalRecord SourcePt} (ex : Execution (R.started src start received) env (m :: before))
    (record : recordOf R src (m :: before) s act = some r) : FrameStep.Allocated m act := by
  have record' : (recordsAt (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens
      (m :: before)).bind (·.get (s, act)) = some r := record
  obtain ⟨made, earlier, f, ⟨sub, ready, same, _⟩, _, _⟩ := left_from before m ex s act r record'
  have reach := newest_reached (execution_suffix _ made earlier ex sub)
  have owned := (owned_reached h free reach).1
  have read := read_ready h free reach ready
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
  have mem : st ∈ made.strands := List.mem_of_find?_eq_some found
  have here : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have reserved := (FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src start received))).frames st mem f here
  rw [StackOrder.frameOrigin owned mem f here] at reserved
  rw [← same, read]
  exact numbered_later before m made earlier ex sub ⟨StackOrder.counted owned mem here, reserved⟩

/-! ## Each activation of a running machine -/

/-- What a reference argument of the entry reaches is outside the entry's activation:
the storage of its caller belongs to an earlier one. -/
theorem admitted_outside {start : EntryStart} {q : Place} (admits : start.admits q.root) :
    outsideAct start.act q = true := by
  unfold outsideAct
  cases root : q.root with
  | binding a y =>
    obtain ⟨rfl, mem⟩ := EntryStart.admits_binding admits root
    rw [EntryStart.act_of_caller mem]
    rfl
  | _ => rfl

/-- Each activation that has a frame in a running machine has a record, whose
entry store holds no reference of its bindings into itself. -/
theorem frames_recorded {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt), NoTransfer R src start received prior →
      Execution (R.started src start received) env (m :: prior) → m.ended = none → ∀ y ∈ m.strands, ∀ g ∈ y.frames,
        ∃ r, recordOf R src (m :: prior) g.act.1 g.act = some r ∧ OutsideRefs r.entry g.act
  | [], m, _, ex, _, y, hy, g, hg => by
    have begun : m = Machine.start (R.started src start received) := ex
    have reach := newest_reached ex
    have shape : y.id = [] ∧ y.frames = [g] ∧ y.completed = false ∧ y.pending = [] ∧ y.mode = .run ∧ g.act = start.act ∧
        m.ended = none := by
      subst begun
      obtain rfl := List.mem_singleton.mp hy
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨id, frames, goes, owes, mode, act, live⟩ := shape
    have ready : Ready m y.id g := ready_of_mem (strandIds_nodup reach) hy live goes owes mode frames
    obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (ready_recorded (R := R) (src := src) ex ready)
    have entry := entry_start ex record
    rw [read_ready h free reach ready, id] at record
    refine ⟨r, by rw [act] at record ⊢; exact record, fun x v ts get refs => ?_⟩
    rw [entry, begun] at get
    rw [act]
    have outside : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places → outsideAct start.act q = true := fun q mem =>
      admitted_outside (Machine.start_admits (EntryStart.mem_of_lookup get) refs mem)
    exact ⟨List.all_eq_true.mpr fun q mem => outside q (.inl mem), List.all_eq_true.mpr fun q mem => outside q (.inr mem)⟩
  | m0 :: before, m, noTail, ex, live, y, hy, g, hg => by
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have reach := newest_reached ex
    have owned0 := (owned_reached h free (newest_reached earlier)).1
    have owned := (owned_reached h free reach).1
    have old : ∀ a : ActId, BegunFrames.Had m0 a →
        ∃ r, recordOf R src (m :: m0 :: before) a.1 a = some r ∧ OutsideRefs r.entry a := by
      rintro _ ⟨x, hx, g0, hg0, rfl⟩
      obtain ⟨r, record, outside⟩ := frames_recorded h free before m0
        (fun n later sub => noTail n later (sub.trans (List.suffix_cons _ _))) earlier (running_of_stepAt step)
        x hx g0 hg0
      obtain ⟨r', record', entry⟩ := entry_kept ex record
      exact ⟨r', record', by rw [entry]; exact outside⟩
    have stays : ∀ {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {u : Store} {es : List RowEvent}
        {entry : SourcePt} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))},
        RunningFrame (w.realized src env start received).code (w.realized src env start received).env m0 s st f →
        st.completed = false →
        (w.realized src env start received).result m0 st f ≠ .ok u es (.tail entry args rel) := by
      intro s st f u es entry args rel run goes res
      obtain ⟨_, live0, found, owes, mode, rest, frames⟩ := run
      have row : RanRow (R.started src start received) m0 s st f rest u es (.tail entry args rel) :=
        { ready := ⟨live0, st, found, goes, owes, mode, rest, frames⟩, found, frames, ran := res }
      exact noTail m0 before (List.suffix_refl _) row
    rcases BegunFrames.step_frames owned0 stays step y hy with all | ⟨g', rest, eq, id, mode, owes, goes, new, inside⟩
    · exact old _ (all g hg)
    · rw [eq] at hg
      rcases List.mem_cons.mp hg with here | later
      · rw [here]
        have ready : Ready m y.id g' := ready_of_mem (strandIds_nodup reach) hy live goes owes mode eq
        have read := read_ready h free reach ready
        have none_ : recordOf R src (m0 :: before) y.id g'.readAct = none := by
          cases record : recordOf R src (m0 :: before) y.id g'.readAct with
          | none => rfl
          | some r =>
            have numbered := recorded_numbered h free earlier record
            rw [read] at numbered
            exact absurd numbered new
        obtain ⟨r, record, entry⟩ := entry_first ex none_ ready
        rw [read, id] at record
        refine ⟨r, record, fun x v ts get refs => ?_⟩
        rw [entry] at get
        exact BegunFrames.begun_outside owned0 owned step live new get refs
      · exact old _ (inside g later)

/-- The reading of a frame that executes a row next has an entry store that
holds no reference of the activation's bindings into itself. -/
theorem reading_outside {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (noTail : NoTransfer R src start received prior) (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    OutsideRefs (R.reading src m prior s f).entry f.readAct := by
  have reach := newest_reached ex
  have read := read_ready h free reach ready
  have owned := (owned_reached h free reach).1
  obtain ⟨live, st, found, _, _, _, rest, frames⟩ := ready
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have here : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  obtain ⟨r, record, outside⟩ := frames_recorded h free prior m noTail ex live st mem f here
  have own : f.act.1 = s := (ExitHistory.frame_ids owned live mem f here).trans (ExitOthers.strand_id found)
  rw [own, ← read] at record
  unfold recordOf at record
  unfold Reader.reading arrivalRead recordKey
  dsimp only
  rw [record, read]
  exact outside

end DescribeProof.EntryRecords
end Kernel
