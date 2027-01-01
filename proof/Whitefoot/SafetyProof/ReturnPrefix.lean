module

public import Whitefoot.ConcurrencyProof.KeptEnds
public import Whitefoot.ContextParts
public import Whitefoot.DescribeProof.MemberTargets
public import Whitefoot.SourceRowsProof
public import Whitefoot.ConcurrencyProof.StepsPass
public import Whitefoot.ConcurrencyProof.FrameRows
public import Whitefoot.ConcurrencyProof.ObjectEvents
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.ObjectsMade
public import Whitefoot.DescribeProof.SiteRows
public import Whitefoot.SafetyProof.EdgeReleases
public import Whitefoot.OwnProofs.BoundValues
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.ExitGuards
public import Whitefoot.OwnProofs.Cover
public import Whitefoot.OwnProofs.RowPrefixPositions

/-! # Which returning rows have run

The last ready occurrence is tested only inside the prior history.
If the very next step is outside that history and leaves the strand
unchanged, the returning row may still be pending. -/

@[expose] public section

namespace Kernel.DescribeProof

open ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {n u m atEnd : Machine SourcePt}
    {prior later xs : List (Machine SourcePt)} {s : StrandId} {under : Strand SourcePt}
    {k saved f : Frame SourcePt} {rest : List (Frame SourcePt)} {rs : List Owned}

private theorem returning_turn
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) n)
    {source : StepSource} (step : stepAt (R.started src start received) env n source = some u)
    (changed : u.strand? s ≠ n.strand? s) (running : n.strand? s = some under) (mode : under.mode = .run) :
    stepBy (R.started src start received) env n s = some u := by
  have own : source.concerns = s := by
    apply Classical.byContradiction
    intro other
    exact changed ((StrandSteps.otherKeeps reach step running (Ne.symm other)).trans running.symm)
  cases source with
  | strand t =>
    have eq : t = s := own
    subst t
    exact step
  | host t =>
    have eq : t = s := own
    subst t
    obtain ⟨_, _, _, _, _, _, _, look, _, waiting, _⟩ := Strands.stepAt_host step
    cases running.symm.trans look
    rw [mode] at waiting
    cases waiting
  | terminate =>
    obtain ⟨_, _, _, same, _⟩ := stepAt_terminate step
    exact (changed (by unfold Machine.strand?; rw [same])).elim

private theorem return_logs (ret : FrameReturns R src prior s under n later k rs atEnd)
    (stack : under.frames = k :: saved :: rest)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) n)
    {source : StepSource} (step : stepAt (R.started src start received) env n source = some u)
    (changed : u.strand? s ≠ n.strand? s) : atEnd.trace.toList <+: u.trace.toList := by
  obtain ⟨_, st, found, _, due, mode, _⟩ := ret.ready
  have equal := Option.some.inj (ret.running.symm.trans found)
  subst st
  have turn := returning_turn reach step changed ret.running mode
  obtain ⟨store, events, ran, rfl⟩ := ret.row
  obtain ⟨_, _, control, rfl⟩ := ReplaySteps.rowNextOfBare (reached_bare reach) (appliesNoWindow_free _ _ _)
    turn ret.running due mode stack ran
  obtain ⟨y, wrote, rfl, _, _⟩ := applyControl_ret_cons control
  let a := n.afterRow under.id store events
  have record : a.record = true :=
    (Machine.afterRow_record _ _ _ _).trans (FrameReach.struct_reaches reach).inv.record
  have pre := FrameSample.emit_grows (m := a) record under.id (activationEnd a k.act)
  have kept := (Machine.emit_record a under.id (activationEnd a k.act)).trans record
  rw [← ExitOthers.strand_id ret.running]
  -- Dropping the activation changes the store. Installing the
  -- caller and committing preserve the trace after the writes.
  change a.trace.toList <+: y.trace.toList
  exact FrameRows.writes_grow (a := a)
    (m := (a.emit under.id (activationEnd a k.act)).dropActivation k.act)
    (m' := y) pre kept wrote

/-- The same strand, including the entire stack, remains installed
at every machine from the pending row through the chosen source. -/
def StillRunning (s : StrandId) (under : Strand SourcePt)
    (first last : List (Machine SourcePt)) : Prop :=
  first <:+ last ∧ ∀ v ys, first <:+ v :: ys → v :: ys <:+ last → v.strand? s = some under

theorem first_strand_change
    (ex : Execution (R.started src start received) env (m :: xs))
    (sub : n :: later <:+ m :: xs) (running : n.strand? s = some under) :
    StillRunning s under (n :: later) (m :: xs) ∨
    ∃ v w ys source, w :: v :: ys <:+ m :: xs ∧ StillRunning s under (n :: later) (v :: ys) ∧
      stepAt (R.started src start received) env v source = some w ∧ w.strand? s ≠ v.strand? s := by
  induction xs generalizing m with
  | nil =>
    refine .inl ⟨sub, ?_⟩
    intro v ys lo hi
    have len := hi.length_le
    simp only [List.length_cons, List.length_nil] at len
    have eq := lo.eq_of_length_le (by simp only [List.length_cons]; omega)
    cases eq
    exact running
  | cons u rest ih =>
    rcases List.suffix_cons_iff.mp sub with eq | older
    · cases eq
      refine .inl ⟨List.suffix_refl _, ?_⟩
      intro v ys lo hi
      cases lo.eq_of_length_le hi.length_le
      exact running
    obtain ⟨⟨source, step⟩, prev⟩ := ex
    rcases ih prev older with still | ⟨v, w, ys, turn, seen, waits, ran, changed⟩
    · by_cases same : m.strand? s = u.strand? s
      · refine .inl ⟨older.trans (List.suffix_cons _ _), ?_⟩
        intro v ys lo hi
        rcases List.suffix_cons_iff.mp hi with eq | earlier
        · cases eq
          exact same.trans (still.2 _ _ older (List.suffix_refl _))
        exact still.2 _ _ lo earlier
      exact .inr ⟨u, m, rest, source, List.suffix_refl _, still, step, same⟩
    exact .inr ⟨v, w, ys, turn, seen.trans (List.suffix_cons _ _), waits, ran, changed⟩

/-- A place unchanged at every intervening step can be read from
either endpoint of the segment. -/
private theorem segment_reads {p : Place}
    (ex : Execution (R.started src start received) env (m :: xs))
    (sub : n :: later <:+ m :: xs)
    (away : ¬ FrameStep.Written (stepEvents n m) p)
    (acts : ∀ a b zs source, b :: a :: zs <:+ m :: xs → n :: later <:+ a :: zs →
      stepAt (R.started src start received) env a source = some b →
      ∀ act name, p.root = .binding act name → act ∉ a.stepActs b source.concerns) :
    FrameReads.Reads n.store m.store p := by
  induction xs generalizing m with
  | nil =>
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact FrameRows.reads_refl _ _
    exact (List.cons_ne_nil _ _ (List.suffix_nil.mp shorter)).elim
  | cons u us ih =>
    rcases List.suffix_cons_iff.mp sub with eq | older
    · cases eq
      exact FrameRows.reads_refl _ _
    obtain ⟨⟨src', step⟩, prev⟩ := ex
    have reach := newest_reached prev
    have pre := ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ n later prev older))
      (ObjectsMade.reaches_between _ _ prev older)
    rw [FrameStep.stepEvents_extend pre (StepSquare.traced reach step)] at away
    have first := ih prev older (by
      rintro ⟨e, mem, h⟩
      exact away ⟨e, List.mem_append_left _ mem, h⟩)
      (fun a b zs source part => acts a b zs source (part.trans (List.suffix_cons _ _)))
    obtain ⟨live, entry, get⟩ := IndependentReads.untouched reach step (p := p) (by
      intro e he x kind writes
      cases over : x.place.overlaps p with
      | false => rfl
      | true => exact (away ⟨e, List.mem_append_right _ he, x, kind, writes, over⟩).elim)
      (acts _ _ _ _ (List.suffix_refl _) older step)
    exact first.trans (FrameReads.reads_of_agree live.symm (fun l h => (get l h).symm) entry.symm)

private theorem unchanged_other {code : Started SiteCode} {source : StepSource}
    (reach : Reaches code env (Machine.start code) u) (step : stepAt code env u source = some m)
    (turn : source ≠ .terminate) (live : m.ended = none)
    (found : u.strand? s = some under) (here : m.strand? s = some under)
    (mode : under.mode = .run) : source.concerns ≠ s := by
  intro same
  cases source with
  | terminate => exact turn rfl
  | host t =>
    have eq : t = s := same
    subst t
    obtain ⟨_, _, _, _, _, _, _, other, _, waiting, _⟩ := Strands.stepAt_host step
    cases found.symm.trans other
    rw [mode] at waiting
    cases waiting
  | strand t =>
    have eq : t = s := same
    subst t
    rcases StrandSteps.ownCount reach step found with ended | ⟨z, hz, count⟩
    · rw [live] at ended
      cases ended
    have eq := Option.some.inj (hz.symm.trans here)
    subst z
    exact Nat.ne_of_lt (Nat.lt_succ_self _) count

/-- While a ready return is pending, every intervening event is
another strand's and none starts the strand already present. -/
theorem StillRunning.events
    (ex : Execution (R.started src start received) env (m :: xs))
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (free : ¬ Race m.trace) (live : m.ended = none)
    (still : StillRunning s under (n :: later) (m :: xs)) (mode : under.mode = .run) :
    ∀ e ∈ stepEvents n m, e.strand ≠ s ∧ e.kind ≠ .start s := by
  induction xs generalizing m with
  | nil =>
    rcases List.suffix_cons_iff.mp still.1 with eq | shorter
    · cases eq
      simp [FrameSample.stepEvents_self]
    exact (List.cons_ne_nil _ _ (List.suffix_nil.mp shorter)).elim
  | cons u us ih =>
    rcases List.suffix_cons_iff.mp still.1 with eq | older
    · cases eq
      simp [FrameSample.stepEvents_self]
    obtain ⟨⟨source, step⟩, prev⟩ := ex
    have reach := newest_reached prev
    have before : StillRunning s under (n :: later) (u :: us) :=
      ⟨older, fun v ys lo hi => still.2 v ys lo (hi.trans (List.suffix_cons _ _))⟩
    have pre := ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ n later prev older))
      (ObjectsMade.reaches_between _ _ prev older)
    have logged := StepSquare.traced reach step
    have old : ¬ Race u.trace := fun race => free (race_of_prefix race ⟨_, logged.symm⟩)
    rw [FrameStep.stepEvents_extend pre logged]
    intro e mem
    rcases List.mem_append.mp mem with left | right
    · exact ih prev old (running_of_stepAt step) before e left
    have found := before.2 u us older (List.suffix_refl _)
    have here := still.2 m _ still.1 (List.suffix_refl _)
    have turn : source ≠ .terminate := by
      rintro rfl
      exact StepSquare.stops step live
    obtain ⟨x, look, _⟩ := (StepEvents.after step).resolve_right (fun h => turn h.1)
    have moving : ForeignNames.Stepping (R.started src start received) env u
        source.concerns x source u m :=
      ⟨reach, look, ForeignNames.joinsDone reach step turn look, .refl _, reach,
        rfl, rfl, step, turn, places u m source reach old step⟩
    refine ⟨?_, fun kind => moving.starts right kind ⟨under, found⟩⟩
    rw [StepsPass.strandOf step turn right]
    exact unchanged_other reach step turn live found here mode

#print axioms StillRunning.events

/-- The event a row makes where the machine holds no window record. -/
def rowEvent (m : Machine SourcePt) (s : StrandId) (ev : RowEvent) : Event :=
  { strand := s, kind := ev.toEvKind, origin := m.originOf s }

theorem made_bare (m : Machine SourcePt) (s : StrandId) :
    KeptEnds.made ⟨none, [], none⟩ m s = rowEvent m s := by
  funext ev
  simp only [KeptEnds.made, rowEvent, WindowStamp.kind_none]

/-- For row events only shared effects could still order the two
sides. A row contains neither joins nor atomic or lifetime ends. -/
private theorem other_row_event {e : Event} {ev : RowEvent}
    (other : e.strand ≠ s) (started : e.kind ≠ .start s)
    (quiet : e.shared = false ∨ (rowEvent m s ev).shared = false) :
    directE e (rowEvent m s ev) = false := by
  unfold directE
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨⟨⟨beq_eq_false_iff_ne.mpr other, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · split
    · rename_i t kind
      refine beq_eq_false_iff_ne.mpr fun eq => started ?_
      have same : s = t := eq
      rw [same]
      exact kind
    · rfl
  · cases ev <;> rfl
  · rcases quiet with h | h
    · rw [h, Bool.false_and]
    · rw [h, Bool.and_false]
  · split
    · rename_i kind
      cases ev <;> cases kind
    · rename_i kind
      cases ev <;> cases kind
    · rfl

private theorem live_before {code : Started SiteCode}
    (path : Reaches code env u m) (live : m.ended = none) : u.ended = none := by
  cases path with
  | refl => exact live
  | step _ _ _ _ first _ => exact running_of_stepAt first

private theorem keeps_until {code : Started SiteCode}
    (reach : Reaches code env (Machine.start code) u)
    (path : Reaches code env u m) (live : m.ended = none) : MemberBeside.Keeps u m := by
  revert live
  induction path with
  | refl => exact fun _ => .refl _
  | step a b d source first rest ih =>
    intro live
    have turn : source ≠ .terminate := by
      rintro rfl
      exact StepSquare.stops first (live_before rest live)
    exact (MemberBeside.keepsStep reach first turn).trans (ih (reach.tail first) live)

open StrandTrace MemberBeside in
/-- Each intervening mover and the pending strand are on separate
branches. Compare its activations with the later, actual access. -/
theorem StillRunning.foreign {v w : Machine SourcePt} {ys : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (v :: ys))
    (still : StillRunning s under (n :: later) (v :: ys))
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (free : ¬ Race v.trace) (step : stepAt (R.started src start received) env v (.strand s) = some w)
    (mode : under.mode = .run) {e : Event} (he : e ∈ stepEvents v w)
    {a b zs source} (part : b :: a :: zs <:+ v :: ys) (lo : n :: later <:+ a :: zs)
    (move : stepAt (R.started src start received) env a source = some b)
    {act : ActId} {name : String} (names : e.names (.binding act name)) :
    act ∉ a.stepActs b source.concerns := by
  intro mem
  have reach := newest_reached ex
  have live := running_of_stepAt step
  have sub := (List.suffix_cons b _).trans part
  have ra := newest_reached (execution_suffix _ a zs ex sub)
  have path := ObjectsMade.reaches_between _ _ ex sub
  have alive := live_before (ObjectsMade.reaches_between _ _ ex part) live
  have turn : source ≠ .terminate := by
    rintro rfl
    exact StepSquare.stops move alive
  have look := still.2 a zs lo sub
  have here := still.2 b _ (lo.trans (List.suffix_cons _ _)) part
  have found := still.2 v ys still.1 (List.suffix_refl _)
  have ne := unchanged_other ra move turn alive look here mode
  have rows := places a b source ra (fun race =>
    free (race_of_prefix race (ObjectPlaces.tracePrefix ra path))) move
  obtain ⟨x, _, mv⟩ := moves ra move turn
  obtain ⟨_, _, own⟩ := moves reach step (by intro h; cases h)
  have active : x.completed = false := mv.adds.active _ _ rfl mv.before
  have pending : under.completed = false := own.adds.active _ _ rfl found
  have log := logged ra
  have pair : ForeignNames.Two (R.started src start received) env a source.concerns s x under := by
    refine ⟨ra, MemberStacks.rows_before rows move, ne,
      sides log mv.before active look pending
        (fun down => ne (noneBelow ra move turn down look pending).symm) ?_,
      mv.before, look, active, pending⟩
    intro up
    rcases up.child with eq | ⟨t, st, ht, member, starter, below⟩
    · exact ne eq
    obtain ⟨_, _, begun⟩ := log.begun t st ht (log.apart ht member).2.1
    rcases begun.span member with ⟨⟨p, hp, _, _, joins⟩, _⟩ | ⟨done, _⟩
    · rw [starter] at hp
      cases Option.some.inj (look.symm.trans hp)
      rw [mode] at joins
      cases joins
    · rw [doneBelow log below ht done x mv.before] at active
      cases active
  have first : ForeignNames.Stepping (R.started src start received) env a
      source.concerns x source a b :=
    ⟨ra, mv.before, ForeignNames.joinsDone ra move turn mv.before, .refl _, ra,
      rfl, rfl, move, turn, rows⟩
  have last : ForeignNames.Stepping (R.started src start received) env a s under (.strand s) v w := by
    refine ⟨ra, look, ?_, keeps_until ra path live, reach, found.trans look.symm,
      rfl, step, ?_, places v w _ reach free step⟩
    · intro _ i hi
      rw [mode] at hi
      cases hi
    · intro h
      cases h
  exact last.foreign (act := act) (name := name) pair
    (siteCode_startArgsAreValues (R.code src)) he (first.compared mem) names

#print axioms StillRunning.foreign

/-- At the first possible difference we need separation only up to
the common access. The following control is not part of the comparison. -/
def ReturnSeparation (n v w : Machine SourcePt)
    (s : StrandId) (events : List RowEvent) : Prop :=
  ∀ (pre : List RowEvent) (z : Access) val post, events = pre ++ .access z val :: post →
    post ≠ [] → (∃ other tail, stepEvents v w = pre.map (rowEvent v s) ++
      rowEvent v s (.access z other) :: tail) →
    FrameStep.Written (stepEvents n v) z.place →
      ∀ e ∈ stepEvents n v, ∀ d ∈ pre.map (rowEvent v s) ++ [rowEvent v s (.access z val)],
      e.shared = false ∨ d.shared = false

/-- A final observation or claim of a decision word may see a
different value. No later access depends on that answer. -/
theorem ReturnSeparation.of_last {v w : Machine SourcePt} {events : List RowEvent}
    (last : ∀ (before : List RowEvent) a value after,
      events = before ++ .access a value :: after → a.shared = true → after = []) :
    ReturnSeparation n v w s events := by
  intro pre z val post eq more _ _ e _ d hd
  right
  rcases List.mem_append.mp hd with early | here
  · obtain ⟨ev, mem, rfl⟩ := List.mem_map.mp early
    cases ev with
    | refBind => rfl
    | access a value =>
      change a.shared = false
      cases shared : a.shared with
      | false => rfl
      | true =>
        obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
        have empty := last left a value (right ++ .access z val :: post)
          (by simpa only [List.append_assoc, List.cons_append] using eq) shared
        simp at empty
  · rw [List.mem_singleton.mp here]
    change z.shared = false
    cases shared : z.shared with
    | false => rfl
    | true => exact (more (last pre z val post eq shared)).elim

#print axioms ReturnSeparation.of_last

/-- An access may be followed by a binding in the same instruction.
Only a plain write can do this, so a shared access last in the access
list is also last in the complete record. -/
private theorem shared_last {P : Type} {r : StrandReach} {row : Row P} {initial out : Store}
    {events : List RowEvent} {ctl : Control P} (ran : execRow r row initial [] = .ok out events ctl)
    (last : ∀ (pre : List Access) a post, RowEvent.accesses events = pre ++ a :: post →
      a.shared = true → post = []) :
    ∀ (before : List RowEvent) a value after,
      events = before ++ .access a value :: after → a.shared = true → after = [] := by
  intro before a value after eq shared
  have empty : RowEvent.accesses after = [] := by
    refine last (RowEvent.accesses before) a (RowEvent.accesses after) ?_ shared
    rw [eq]
    exact RowEvent.accesses_append before (.access a value :: after)
  revert eq
  refine execRow_induction r row initial out events ctl ran
    (fun _ es => es = before ++ .access a value :: after → after = []) ?_ ?_
  · simp
  intro current store acc x added next t path move rest ih split
  have suffix : ∃ mid, added = mid ++ .access a value :: after := by
    rcases List.append_eq_append_iff.mp split with ⟨mid, _, right⟩ | ⟨mid, _, right⟩
    · exact ⟨mid, right⟩
    cases mid with
    | nil => exact ⟨[], right.symm⟩
    | cons hd tl =>
      have tail : after = tl ++ added := (List.cons.inj right).2
      rw [tail, RowEvent.accesses_append, move.one_access] at empty
      simp at empty
  obtain ⟨mid, right⟩ := suffix
  have mem : RowEvent.access a value ∈ added := by
    rw [right]
    exact List.mem_append_right _ List.mem_cons_self
  have same : a = x := by
    rcases ExitSeparate.added_shape move _ mem with ⟨_, h⟩ | ⟨_, _, _, h⟩
    · cases h
      rfl
    · cases h
  rw [same] at shared
  have one : added.length = 1 := by
    cases move with
    | write ha _ _ =>
      have off : x.shared = false := by
        rw [ha]
        exact StepCounts.notShared (by simp) rfl
      rw [off] at shared
      cases shared
    | _ => rfl
  rw [right, List.length_append, List.length_cons] at one
  exact List.length_eq_zero_iff.mp (by omega)

/-- Apply the ownership row's access indices to this exact execution.
The cut index counts accesses, excluding reference binding records. -/
theorem ReturnSeparation.of_row {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {v w : Machine SourcePt} (d : RowRun C P Ty)
    (last : ∀ x : RowAccess d, x.access.shared = true →
      (RowEvent.accesses x.prior).length + 1 = (nodeAccesses d.widths d.context d.input d.node.evs).length) :
    ReturnSeparation n v w s d.events := by
  apply ReturnSeparation.of_last
  apply shared_last d.result
  intro pre a post eq shared
  have get : (RowEvent.accesses d.events)[pre.length]? = some a := by
    rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  obtain ⟨x, index⟩ := d.access_at pre.length (List.getElem?_eq_some_iff.mp get).1
  have hit := x.access_get
  rw [index, get] at hit
  have end_ := last x (by rw [← Option.some.inj hit]; exact shared)
  rw [index, ← d.access_count, eq, List.length_append, List.length_cons] at end_
  exact List.length_eq_zero_iff.mp (by omega)

#print axioms ReturnSeparation.of_row

private theorem word_last {Ty : Type} [DecidableEq Ty] {kw : ReadWidths}
    {c : Ctx Ty} {st : AState Ty} {k : Nat} {h : RPlace Ty} {claim : Bool}
    {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (made : evAccesses kw c st k (.decide h claim) = left ++ sa :: right)
    (word : sa.isWord = true) : right = [] := by
  simp only [evAccesses] at made
  rcases List.append_eq_append_iff.mp made with ⟨mid, _, eq⟩ | ⟨mid, split, eq⟩
  · cases mid with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      rw [← eq.1] at word
      cases word
    | cons a mid =>
      simp only [List.cons_append, List.cons.injEq] at eq
      have len := congrArg List.length eq.2
      simp only [List.length_cons, List.length_nil, List.length_append] at len
      exact List.length_eq_zero_iff.mp (by omega)
  · cases mid with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      rw [eq.1] at word
      cases word
    | cons a mid =>
      have mem : sa ∈ resolveAccesses kw c st h := by
        rw [split, (List.cons.inj eq).1]
        exact List.mem_append_right _ List.mem_cons_self
      rw [OffWord.resolve sa mem] at word
      cases word

/-- Only the static decision event can account for a shared access.
It comes first, and its word follows all accesses of the handle.
It remains to check the events after the decision on this return. -/
theorem ReturnSeparation.of_return {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {v w : Machine SourcePt} (d : RowWhole C P Ty) {rs : List Owned} (ret : d.ctl = .ret rs)
    (tail : ∀ h claim post, d.node.evs = .decide h claim :: post →
      nodeAccessesFrom d.widths d.context 1 (evStep d.context d.input (.decide h claim)).1 post = []) :
    ReturnSeparation n v w s d.events := by
  apply ReturnSeparation.of_row d.toRowRun
  intro x shared
  obtain ⟨pre, e, post, left, sa, right, events, made, count, matched, _⟩ := x.matched
  have word : sa.isWord = true := by
    cases plain : sa.isWord with
    | true => rfl
    | false =>
      obtain ⟨l, _, hit⟩ := List.any_eq_true.mp (matched_storage matched plain)
      have near := StackOrder.return_accessible d ret x (l := l) (Bool.and_eq_true_iff.mp hit).1
      unfold Access.shared at shared
      split at shared
      · rename_i o root
        rw [root] at near
        exact False.elim near
      · cases shared
  have mem : sa ∈ left ++ sa :: right := List.mem_append_right _ List.mem_cons_self
  rw [← made] at mem
  obtain ⟨h, claim, rfl, _⟩ := word_event mem word
  have atNode : d.b.nodes[d.j]? = some d.node := d.atWhole.trans (congrArg some d.full)
  have first := Guards.decide_first (Guards.atomicsFormed_of_form d.runs.1.2.1 d.body) atNode events
  subst pre
  have empty := word_last made word
  subst right
  change evAccesses d.widths d.context d.input 0 (.decide h claim) = left ++ [sa] at made
  change (RowEvent.accesses x.prior).length = 0 + left.length at count
  change d.node.evs = .decide h claim :: post at events
  rw [count, events, nodeAccesses, nodeAccessesFrom, tail h claim post events, made]
  simp

#print axioms ReturnSeparation.of_return

/-- Only the node at this return, with the widths used to compare
this execution, needs a check after a leading decision. -/
def DecisionEndsAt {C P Ty : Type} [Code C P] [DecidableEq Ty]
    (Q : SeqRun C P Ty) (a : Machine P) (g : Frame P) : Prop :=
  ∀ fn j (b : Body Ty) (node : Node Ty) input,
    Q.nodeOf g.point = some (fn, j) → Q.prog[fn]? = some b →
    b.nodes[j]? = some node → Q.stateAt fn j = some input →
    ∀ h claim post, node.evs = .decide h claim :: post →
      let c := ctxAt Q.tc (Q.pr fn) b j
      nodeAccessesFrom (keyWidths (Q.val a g)) c 1 (evStep c input (.decide h claim)).1 post = []

theorem ReturnSeparation.of_running {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {Q : SeqRun C P Ty} {a : Machine P} {st : Strand P} {g : Frame P}
    {t : Store} {es : List RowEvent} {K : Machine P → Prop} {v w : Machine SourcePt}
    (reach : Q.ReachedWith K a) (run : Q.Running a s st g)
    (res : Q.result a st g = .ok t es (.ret rs)) (tail : DecisionEndsAt Q a g) :
    ReturnSeparation n v w s es := by
  refine BoundValues.whole_row reach run res fun d hQ ha hst hg ht he => ?_
  subst hQ ha hst hg ht he
  have actual := d.result
  rw [d.starts] at actual
  unfold Realized.result at res
  have ret := (RowResult.ok.inj (actual.symm.trans res)).2.2
  exact ReturnSeparation.of_return d ret
    (tail d.fn d.j d.b d.node d.input d.point d.body
      (d.atWhole.trans (congrArg some d.full)) d.state)

#print axioms ReturnSeparation.of_running

/-- Both rows access the first place on which their input stores
disagree. A conflicting write unordered with that prefix would
already be a race in the history ending at the actual step. -/
private theorem replay_pending {v w : Machine SourcePt} {ys : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (v :: ys))
    (still : StillRunning s under (n :: later) (v :: ys)) (free : ¬ Race w.trace)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (turn : stepBy (R.started src start received) env v s = some w)
    (found : v.strand? s = some under) (due : under.pending = []) (mode : under.mode = .run)
    (stack : under.frames = k :: saved :: rest)
    {t evs} (ran : execRow under.reach (Code.rowAt (R.code src) k.point k.act)
      n.store [] = .ok t evs (.ret rs))
    (apart : ReturnSeparation n v w s evs) :
    ∀ ev ∈ evs, ∃ e ∈ stepEvents v w, e.kind = ev.toEvKind := by
  have reach := newest_reached ex
  have step : stepAt (R.started src start received) env v (.strand s) = some w := turn
  have sub := still.1
  have freeV : ¬ Race v.trace := fun race =>
    free (race_of_prefix race ⟨_, (StepSquare.traced reach step).symm⟩)
  have different := StillRunning.events ex places freeV (running_of_stepAt step) still mode
  obtain ⟨out, events, ctl, end_, eff, actual, control, done⟩ :=
    ReplaySteps.rowNext turn found due mode stack
  obtain ⟨more, _, logged, _⟩ := KeptEnds.rowEvents (FrameReach.struct_reaches reach).inv.record
    (st := under) control
  have bare := reached_bare reach
  rw [rowStamp_bare (R.started src start received) (Machine.bare_members bare) out
    (Machine.bare_strand bare found) k (saved :: rest) ctl, made_bare] at logged
  have recorded : ∀ ev ∈ events, ∃ e ∈ stepEvents v w, e.kind = ev.toEvKind := by
    intro ev mem
    refine ⟨rowEvent v s ev, ?_, rfl⟩
    rw [done, logged, ExitOthers.strand_id found]
    exact List.mem_append_left _ (List.mem_map_of_mem mem)
  rcases RowSplits.splits _ ran actual with ⟨rfl, rfl⟩ | ⟨pre, z, val, other, post, tail, eq, eq', diff⟩
  · exact recorded
  by_cases final : post = []
  · subst post
    rw [eq]
    rw [eq'] at recorded
    intro ev mem
    rcases List.mem_append.mp mem with early | here
    · exact recorded ev (List.mem_append_left _ early)
    rw [List.mem_singleton.mp here]
    exact recorded (.access z other) (List.mem_append_right _ List.mem_cons_self)
  have eventsAt : stepEvents v w = pre.map (rowEvent v s) ++
      rowEvent v s (.access z other) :: (tail.map (rowEvent v s) ++ more) := by
    rw [done, logged, eq', List.map_append, List.map_cons, ExitOthers.strand_id found]
    simp only [List.append_assoc, List.cons_append]
  have no := apart pre z val post eq final ⟨other, _, eventsAt⟩
  apply False.elim
  apply diff
  have acts : ∀ a b zs source, b :: a :: zs <:+ v :: ys → n :: later <:+ a :: zs →
      stepAt (R.started src start received) env a source = some b →
      ∀ act name, z.place.root = .binding act name → act ∉ a.stepActs b source.concerns := by
    intro a b zs source part lo move act name root
    have he : rowEvent v s (.access z other) ∈ stepEvents v w := by
      rw [eventsAt]
      exact List.mem_append_right _ List.mem_cons_self
    exact still.foreign ex places freeV step mode he part lo move
      (StepsPass.names_access (z := z) rfl root)
  refine segment_reads ex sub ?_ acts
  rintro ⟨e, he, x, kind, writes, over⟩
  have before := ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ n later ex sub))
    (ObjectsMade.reaches_between _ _ ex sub)
  obtain ⟨between, append⟩ := before
  have trace : w.trace.toList = n.trace.toList ++ (stepEvents n v ++
      (pre.map (rowEvent v s) ++ rowEvent v s (.access z other) ::
        (tail.map (rowEvent v s) ++ more))) := by
    rw [StepSquare.traced reach step, eventsAt, StepCounts.stepEvents_append append.symm,
      ← append, List.append_assoc]
  have ne := (different e he).1
  have separate := no ⟨e, he, x, kind, writes, over⟩
  apply free
  apply AdjacentRace.race_of_apart trace he
  · have overlap : x.overlaps z = true := over
    simp [conflictE, kind, rowEvent, RowEvent.toEvKind, ne, overlap, writes]
  · intro d hd r hr
    obtain ⟨otherStrand, started⟩ := different d hd
    rcases List.mem_append.mp hr with prior | here
    · obtain ⟨ev, mem, rfl⟩ := List.mem_map.mp prior
      exact other_row_event otherStrand started
        (separate d hd _ (List.mem_append_left _ (List.mem_map_of_mem mem)))
    rw [List.mem_singleton.mp here]
    exact other_row_event otherStrand started (separate d hd _ (List.mem_append_right _ List.mem_cons_self))

/-- Use the actual step at the first strand change. Its final
result and the values carried by access events need not agree. -/
theorem replay_return_logs {v w : Machine SourcePt} {ys : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs))
    (sub : w :: v :: ys <:+ m :: xs)
    (still : StillRunning s under (n :: later) (v :: ys))
    {source : StepSource} (step : stepAt (R.started src start received) env v source = some w)
    (changed : w.strand? s ≠ v.strand? s)
    (ret : FrameReturns R src prior s under n later k rs atEnd)
    (stack : under.frames = k :: saved :: rest)
    {t evs} (ran : execRow under.reach (Code.rowAt (R.code src) k.point k.act)
      n.store [] = .ok t evs (.ret rs))
    (free : ¬ Race m.trace)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (apart : ReturnSeparation n v w s evs) :
    ∀ ev ∈ evs, ∃ e ∈ stepEvents n m, e.kind = ev.toEvKind := by
  have found := still.2 v ys still.1 (List.suffix_refl _)
  obtain ⟨_, st, old, active⟩ := ret.ready
  have eq := Option.some.inj (old.symm.trans ret.running)
  subst st
  have earlier := execution_suffix _ v ys ex ((List.suffix_cons w _).trans sub)
  have reach := newest_reached earlier
  have logs := ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ w _ ex sub))
    (ObjectsMade.reaches_between _ _ ex sub)
  have turn := returning_turn reach step changed found active.2.2.1
  have replay := replay_pending earlier still (fun h => free (race_of_prefix h logs)) places
    turn found active.2.1 active.2.2.1 stack ran apart
  have pre := ObjectPlaces.tracePrefix
    (newest_reached (execution_suffix _ n later earlier still.1))
    (ObjectsMade.reaches_between _ _ earlier still.1)
  have through := StepSquare.traced reach step
  have toW : n.trace.toList <+: w.trace.toList := pre.trans ⟨_, through.symm⟩
  obtain ⟨extra, eq⟩ := logs
  intro ev mem
  obtain ⟨e, he, kind⟩ := replay ev mem
  refine ⟨e, ?_, kind⟩
  rw [FrameStep.stepEvents_extend toW eq.symm,
    FrameStep.stepEvents_extend pre through]
  exact List.mem_append_left _ (List.mem_append_right _ he)

#print axioms first_strand_change
#print axioms replay_return_logs

theorem unchanged_return_empty (here : m.strand? s = some under)
    (ready : Ready m s f ∨ Reader.WaitsAtGuard m s f)
    (member : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true)
    (stack : under.frames = k :: saved :: rest) {t evs}
    (ran : execRow under.reach (Code.rowAt (R.code src) k.point k.act) n.store [] =
      .ok t evs (.ret rs)) : evs = [] := by
  have top : ∃ fs, under.frames = f :: fs := by
    rcases ready with ⟨_, z, look, _, _, _, fs, frames⟩ | ⟨z, fs, _, _, _, _, look, _, _, frames⟩
    all_goals
      have equal := Option.some.inj (here.symm.trans look)
      subst z
      exact ⟨fs, frames⟩
  obtain ⟨fs, frames⟩ := top
  have eq := (List.cons.inj (stack.symm.trans frames)).1
  subst k
  obtain ⟨called, phase⟩ := Bool.and_eq_true_iff.mp member
  obtain ⟨a, role⟩ := Option.isSome_iff_exists.mp called
  have returns : f.point.returnsMember = true := by
    simp only [SourcePt.returnsMember, called, phase, Bool.true_or, Bool.and_true]
  exact (MemberStacks.return_row (c := R.code src) role returns ran).2.1

/-- If a different strand took the last step and the same frame
is still on top at the member return, its row has no events. -/
theorem return_prefix_or_pending
    (ex : Execution (R.started src start received) env (m :: xs))
    (path : u :: prior <:+ m :: xs)
    (ready : Ready m s f ∨ Reader.WaitsAtGuard m s f)
    (member : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true)
    (ret : FrameReturns R src prior s under n later k rs atEnd)
    (stack : under.frames = k :: saved :: rest) :
    atEnd.trace.toList <+: m.trace.toList ∨
      (u :: prior <:+ xs ∧ prior = n :: later ∧ u.strand? s = some under) := by
  have run := execution_suffix _ u prior ex path
  have sub := ret.before.trans (List.suffix_cons u prior)
  obtain ⟨x, next, source, step⟩ := next_machine _ n later run sub
    (Nat.lt_succ_of_le ret.before.length_le)
  have reach := newest_reached (execution_suffix _ n later run sub)
  by_cases same : x.strand? s = n.strand? s
  · have here := same.trans ret.running
    rcases List.suffix_cons_iff.mp next with eq | old
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rcases List.suffix_cons_iff.mp path with eq | earlier
      · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        obtain ⟨t, evs, ran, rfl⟩ := ret.row
        have empty := unchanged_return_empty (R := R) (src := src) (n := n) here ready member stack ran
        subst evs
        left
        rw [FormsProof.afterRow_events, List.map_nil, Machine.emit_nil]
        exact ObjectPlaces.tracePrefix reach (ObjectsMade.reaches_between _ _ ex sub)
      · exact .inr ⟨earlier, rfl, here⟩
    have live : x.ended = none := by
      obtain ⟨_, _, _, move⟩ := next_machine _ x (n :: later) run next
        (Nat.lt_succ_of_le old.length_le)
      exact running_of_stepAt move
    have stays : (FrameSlot.mk s under.frames.tail.length k.act).Through (n :: later) (x :: n :: later) := by
      rw [stack, List.tail_cons]
      refine ⟨List.suffix_cons _ _, fun v ys left right => ?_⟩
      rcases List.suffix_cons_iff.mp right with eq | prev
      · cases eq
        exact FrameSlot.at_top here stack
      · cases prev.eq_of_length_le left.length_le
        exact FrameSlot.at_top ret.running stack
    obtain ⟨_, z, found, active⟩ := ret.ready
    exact (ret.last x _ old (Nat.lt_succ_self _) stays ⟨live, z, same.trans found, active⟩).elim
  have within := next.trans path
  exact .inl ((return_logs ret stack reach step same).trans
    (ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ x _ ex within))
      (ObjectsMade.reaches_between _ _ ex within)))

#print axioms return_prefix_or_pending

end Kernel.DescribeProof
