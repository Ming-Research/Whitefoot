module

public import Whitefoot.ConcurrencyProof.OwedReceivers
public import Whitefoot.DescribeProof.ClauseReads.RootsLeft
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.OwnProofs.OtherSteps

/-!
# From the machine after a row to the strand's next arrival (part L8, #2026)

The machine after a source row can owe releases, and its strand can wait there for the
contexts it started. The store with the owed releases made is what the arrivals
of the row's edge are compared with (`Reader.EdgeTakenBy`). Until the strand
comes to its next row that store stays the same at every root the strand can
read (`store_since`): a release the strand makes was owed (`own_keeps`), the end
of life of an object owes the release of a root no strand reads, and the other
sources write elsewhere (`source_keeps`).

A join of every started context writes nothing and ends only the activations
those contexts began in (`join_ends`), so from the row that waits there to the
machine at which the strand runs again the store is the same at those roots, and
no reference the strand can read is ended (`join_since`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Arrivals

open ReadyArrivalsProof StrandLocal Others OtherSteps FormsProof StepShares

/-! ## The store with the owed releases made -/

section Owed

variable {P : Type} {Z : Root → Prop}

/-- The places of the releases among steps a strand owes. -/
def owedOf (ps : List Pending) : List Place :=
  ps.filterMap fun
    | .release p _ => some p
    | _ => none

theorem owedPlaces_eq (st : Strand P) : st.owedPlaces = owedOf st.pending := by
  unfold Strand.owedPlaces owedOf
  refine congrArg (List.filterMap · st.pending) (funext fun p => ?_)
  cases p <;> rfl

theorem owedOf_append (xs ys : List Pending) : owedOf (xs ++ ys) = owedOf xs ++ owedOf ys :=
  List.filterMap_append

theorem owedOf_ends {ps : List Pending} (h : ∀ q ∈ ps, ∃ o r, q = Pending.endOfLife o r) : owedOf ps = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun q hq => ?_
  obtain ⟨o, r, rfl⟩ := h q hq
  rfl

/-- Emptying the same places keeps two stores the same at what `Z` names. -/
theorem sameOn_all : ∀ (ps : List Place) {s t : Store}, SameOn Z s t → SameOn Z (s.emptied ps) (t.emptied ps)
  | [], _, _, h => h
  | p :: ps, _, _, h => sameOn_all ps (sameOn_empty h p)

/-- Places under roots `Z` does not name can be emptied. -/
theorem sameOn_off : ∀ (ps : List Place) (u : Store), (∀ p ∈ ps, ¬ Z p.root) → SameOn Z u (u.emptied ps)
  | [], u, _ => .refl u
  | p :: ps, _, off => (sameOn_empty_off (off p List.mem_cons_self)).trans
      (sameOn_off ps _ fun q hq => off q (List.mem_cons_of_mem _ hq))

end Owed

section Machines

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P}

/-- The source rows that continue at once owe only releases and ends of life
without a receiver. A tail transfer can retire an activation, and the supplied
close can deliver a state to a binding, changing a readable root. -/
def CleanupOnly (ps : List Pending) : Prop := ∀ q ∈ ps, match q with
  | .release .. => True
  | .endOfLife _ r => r = none
  | .drop _ => False

theorem CleanupOnly.replace {head : Pending} {tail more : List Pending}
    (h : CleanupOnly (head :: tail)) (fresh : CleanupOnly more) : CleanupOnly (more ++ tail) := by
  intro q mem
  exact (List.mem_append.mp mem).elim (fresh q) fun old => h q (List.mem_cons_of_mem _ old)

/-- A step of a strand that runs in an activation and does not come to a row
next is one it owes: with the owed releases made, the store holds after the step
what it held before at each root the strand can read. -/
theorem own_keeps (reach : R.run.Reached m) (after : R.run.Edge m (.strand s) m') (found : m.strand? s = some st) (mode : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames : st.frames = g :: callers) (waits : ¬ Ready m s g)
    (plain : CleanupOnly st.pending) (step : stepBy R.code R.env m s = some m') :
    ∃ st', m'.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧ st'.holding = st.holding ∧ CleanupOnly st'.pending ∧
      SameOn (Readable ActOrder.machine.home s st.holding) (m.store.emptied st.owedPlaces) (m'.store.emptied st'.owedPlaces) := by
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨z, hz, running⟩, _⟩ := stepStrand_next_shape next
  obtain rfl := Option.some.inj (found.symm.trans hz)
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have sid : st.id = s := ExitOthers.strand_id found
  have set : ∀ (M : Machine P) (X : Strand P) (e : List Effect), M.strands = m.strands → X.id = s →
      (commit (M.setStrand X) e).strand? s = some X := by
    intro M X e same id_
    rw [ExitOthers.commit_strand?]
    refine FrameStep.strand?_setStrand_self M (y := st) id_ ?_
    unfold Machine.strand?
    rw [same]
    exact found
  cases due : st.pending with
  | nil => exact absurd ⟨live, st, found, running, due, mode, callers, frames⟩ waits
  | cons head tail =>
    rw [due] at plain
    cases head with
    | endOfLife o receiver =>
      have none_ : receiver = none := plain _ List.mem_cons_self
      subst none_
      obtain ⟨m₁, pend, ends, eq⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      have extends' := (ConsumeKeeps.endOfLife_shape ends).1
      have fresh := (OtherStep.endOfLife_ended reach.2.2.1.owes mem due ends).2
      have there : m'.strand? s = some { st with steps := st.steps + 1, pending := pend ++ tail } := by
        rw [eq]
        exact set _ _ _ extends'.strands sid
      refine ⟨_, there, mode, frames, rfl, plain.replace ?_, ?_⟩
      · obtain ⟨root, walk, eq⟩ := (ConsumeKeeps.endOfLife_shape ends).2
        show CleanupOnly pend
        rw [eq]
        intro a mem
        obtain rfl := List.mem_singleton.mp mem
        trivial
      have same : m'.store = m.store := by
        rw [eq]
        exact extends'.store
      -- the root of an object whose life ended is not one the strand holds
      have off : ∀ p ∈ owedOf pend, ¬ Readable ActOrder.machine.home s st.holding p.root := by
        intro p hp
        obtain ⟨q, hq, is⟩ := List.mem_filterMap.mp hp
        have ended := fresh q hq
        cases q with
        | endOfLife _ _ => cases is
        | drop _ => cases is
        | release p' walk =>
          obtain rfl := Option.some.inj is
          obtain ⟨o', b, _, _, rfl⟩ := ended
          have mem' := List.mem_of_find?_eq_some there
          cases kind : b.kind with
          | frozen => exact id
          | word => exact id
          | shared =>
            intro held
            rw [kind] at hq
            obtain ⟨x, look, dead⟩ := ExitHistory.pendingObjectsEnded after.arrived _ mem'
              (⟨ObjKind.root .shared o', []⟩ : Place) walk .shared o' (List.mem_append_left _ hq) rfl
            obtain ⟨x', look', alive⟩ := after.live _ mem' o' (.inl held)
            obtain rfl := Option.some.inj (look.symm.trans look')
            rw [dead] at alive
            cases alive
      rw [owedPlaces_eq, owedPlaces_eq, due, same]
      show SameOn _ (m.store.emptied (owedOf tail)) (m.store.emptied (owedOf (pend ++ tail)))
      rw [owedOf_append]
      have split : m.store.emptied (owedOf pend ++ owedOf tail) =
          (m.store.emptied (owedOf pend)).emptied (owedOf tail) := List.foldl_append
      rw [split]
      exact sameOn_all _ (sameOn_off _ _ off)
    | release q w =>
      obtain ⟨m₁, pend, e, released, eq⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, put, extends', ends⟩ := ConsumeKeeps.release_shape released
      refine ⟨{ st with steps := st.steps + 1, pending := pend ++ tail }, ?_, mode, frames, rfl, plain.replace ?_, ?_⟩
      · rw [eq]
        exact set _ _ _ extends'.strands sid
      · intro a mem
        obtain ⟨_, rfl⟩ := (JoinWrites.releaseLog (W := fun _ => True) released trivial).2.2 _ mem
        rfl
      · have same : m'.store = store := by
          rw [eq]
          exact extends'.store
        rw [owedPlaces_eq, owedPlaces_eq, due, same]
        show SameOn _ (((m.store.put q none).getD m.store).emptied (owedOf tail)) (store.emptied (owedOf (pend ++ tail)))
        rw [owedOf_append, owedOf_ends ends, put]
        exact .refl _
    | drop a => exact False.elim (plain _ List.mem_cons_self)

/-- From the machine `x`, at which the strand runs in an activation, to a later
one before which it came to no row of it: with the owed releases made, the store
holds the same at each root the strand can read. -/
theorem store_since {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (mode0 : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames0 : st.frames = g :: callers) (plain : CleanupOnly st.pending) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → R.Landed y →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ¬ Ready n s g) →
      ∃ st', y.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧ st'.holding = st.holding ∧ CleanupOnly st'.pending ∧
        SameOn (Readable ActOrder.machine.home s st.holding) (x.store.emptied st.owedPlaces) (y.store.emptied st'.owedPlaces) := by
  have here : ∃ st', x.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧ st'.holding = st.holding ∧ CleanupOnly st'.pending ∧
      SameOn (Readable ActOrder.machine.home s st.holding) (x.store.emptied st.owedPlaces) (x.store.emptied st'.owedPlaces) :=
    ⟨st, found0, mode0, frames0, rfl, plain, .refl _⟩
  intro before
  induction before with
  | nil =>
    intro y _ _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex lands sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    obtain ⟨lands0, reach, run, next⟩ := lands.back (newest_reached earlier) step
    have live0 := running_of_stepAt step
    obtain ⟨st1, found, mode, frames, holds, plain1, since⟩ :=
      ih y0 earlier lands0 shorter live0 fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have waits : ¬ Ready y0 s g := by
      refine none_ y0 before (List.suffix_refl _) ?_
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    by_cases mine : from_ = .strand s
    · subst mine
      obtain ⟨st2, found', mode', frames', holds', plain2, since'⟩ := own_keeps reach next found mode frames waits plain1 step
      rw [holds] at since'
      exact ⟨st2, found', mode', frames', holds'.trans holds, plain2, since.trans since'⟩
    · have busy : st1.frames ≠ [] := by
        rw [frames]
        exact List.cons_ne_nil _ _
      have away := not_supplied (R := R.run) found (not_at_host mode) step
      have same : y.strand? s = y0.strand? s := record_kept reach found mine away step live
      have kept := source_keeps reach run next step mine away found busy
      rw [holds] at kept
      exact ⟨st1, same.trans found, mode, frames, holds, plain1, since.trans (sameOn_all _ kept)⟩

/-! ## The wait at a join -/

private theorem dropped_kept : ∀ (acts : List ActId) (u : Store) {a : ActId}, a ∉ acts →
    (a ∈ (dropped acts u).acts ↔ a ∈ u.acts)
  | [], _, _, _ => Iff.rfl
  | act :: acts, u, a, no => by
    have ne : a ≠ act := fun eq => no (by rw [eq]; exact List.mem_cons_self)
    refine (dropped_kept acts (u.dropActivation act) fun mem => no (List.mem_cons_of_mem _ mem)).trans ?_
    simp [Store.dropActivation, ne]

/-- Both kinds of join retire only the joined activations, after putting
any results. Neither the drops nor the scope ends affect the caller. -/
theorem retire_joined {ids : List StrandId} (notMine : s ∉ ids) (holding : List ObjId) (w : Machine P) :
    SameOn (Readable ActOrder.machine.home s holding) w.store (dropped (ids.map fun i => (i, 0)) w.store) ∧
    ∃ new : List Event, (w.emit s ((ids.map fun i => (i, 0)).flatMap (activationEnd w))).trace =
      w.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s holding) e := by
  obtain ⟨E, ending, endKinds⟩ := emit_appends w s ((ids.map fun i => (i, 0)).flatMap (activationEnd w))
  refine ⟨⟨fun _ reads => dropped_reads (home := ActOrder.machine.home) (fun _ _ => rfl) w.store notMine reads, fun a _ (reads : a.1 = s) => ?_⟩,
    E, ending, fun x hx => ?_⟩
  · refine dropped_kept _ _ fun ended => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ended
    have eq : i = s := reads
    exact notMine (eq ▸ hi)
  · obtain ⟨act, ha, kind⟩ := List.mem_flatMap.mp (endKinds x hx)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨roots, kind, all⟩ := OwedRetire.activationEnd_own kind
    refine ExitOthers.evApart_scopeEnd kind fun r hr => ?_
    obtain ⟨y, rfl⟩ := all r hr
    exact OwedRetire.own_unread (s := i) (home := ActOrder.machine.home) rfl fun same => notMine (same ▸ hi)

/-- Completing either kind of join makes the waiting strand ready at the
successor. This uses only the strand record, independently of the results. -/
theorem join_resumes {Q : SeqRun C P Ty} (hfrom : Q.StepFrom m s st m') (pend : st.pending = []) {ids : List StrandId} {next : P}
    {g : Frame P} {callers : List (Frame P)} (frames : st.frames = g :: callers) (mode : st.mode = .joining ids [] next) :
    ∃ st', m'.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: callers ∧
      st'.pending = [] ∧ st'.holding = st.holding ∧ st'.completed = st.completed := by
  have found := hfrom.2.2.1
  have sid : st.id = s := ExitOthers.strand_id found
  obtain ⟨n, e, raw, rfl⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  obtain ⟨live, ⟨st0, found0, running⟩, unspent⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (found.symm.trans found0)
  have strands := ReplaySteps.joining_strands live found running unspent pend mode raw
  have at_ := Strands.strandAt_setL_self (xs := m.strands) (i := s)
    (st := Strand.goto { st with steps := st.steps + 1, mode := .run } next) found (by simp [Strand.goto, frames])
  rw [← strands] at at_
  refine ⟨_, at_, by simp [Strand.goto, frames], ?_, by simp [Strand.goto, frames, pend],
    by simp [Strand.goto, frames], by simp [Strand.goto, frames]⟩
  show (Strand.goto { st with steps := st.steps + 1, mode := .run } next).frames = _
  unfold Strand.goto
  simp [frames]

/-- The step of a strand that waits for every context its activation started:
the results of none go to a binding, so the join writes nothing, and it ends only
the activations those contexts began in. -/
theorem join_ends {Q : SeqRun C P Ty} (hfrom : Q.StepFrom m s st m') (pend : st.pending = []) {ids : List StrandId} {next : P}
    {g : Frame P} {callers : List (Frame P)} (frames : st.frames = g :: callers) (mode : st.mode = .joining ids [] next)
    (free : ∀ i ∈ ids, ((Strands.strandAt m.strands i).bind (·.resultTo)).isNone = true) :
    ∃ st', m'.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: callers ∧
      st'.pending = [] ∧ st'.holding = st.holding ∧ st'.completed = st.completed ∧
      SameOn (Readable ActOrder.machine.home s st.holding) m.store m'.store ∧
      ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s st.holding) e := by
  have reach := hfrom.1
  have found := hfrom.2.2.1
  obtain ⟨z, hz, run, stack, owes, holds, active⟩ := join_resumes hfrom pend frames mode
  obtain ⟨n, e, raw, rfl⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  obtain ⟨live, ⟨st0, found0, running⟩, unspent⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (found.symm.trans found0)
  have done := Hold.joining_done live found running unspent pend mode raw
  obtain ⟨w, results, stored, emitted⟩ := joining_writes live found running unspent pend mode raw
  have notMine : s ∉ ids := joined_frameless reach done found (by rw [frames]; exact List.cons_ne_nil _ _)
  obtain ⟨J, joined, joinKinds⟩ := emit_appends m s (ids.map EvKind.join)
  obtain ⟨drops, E, ending, apart⟩ := retire_joined notMine st.holding w
  have untouched := joinResults_none ids results fun i hi => by
    rw [Machine.emit_strands]
    exact free i hi
  refine ⟨z, hz, run, stack, owes, holds, active, ?_, J ++ E, ?_, fun x hx => ?_⟩
  · show SameOn _ _ n.store
    rw [stored]
    rw [show w.store = m.store by rw [untouched, Machine.emit_store]] at drops ⊢
    exact drops
  · show n.trace = _
    rw [emitted, ending, untouched, joined]
    simp
  · rcases List.mem_append.mp hx with hx | hx
    · refine apart_of_inert ?_
      obtain ⟨i, _, eq⟩ := List.mem_map.mp (joinKinds x hx)
      rw [← eq]
      exact True.intro
    · exact apart x hx

/-- The last event of the node at which a frame stands joins every context the
activation started. -/
def JoinsAll (R : Realized C P Ty) (g : Frame P) : Prop :=
  ∀ fn j b node, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
    node.evs.getLast? = some Ev.join

/-- A strand that waits at a node that joins every started context waits for
contexts whose results go to no binding. -/
theorem joins_free {Q : SeqRun C P Ty} (reach : Q.Reached m) (found : m.strand? s = some st) {ids : List StrandId} {next : P} {g : Frame P}
    {callers : List (Frame P)} (frames : st.frames = g :: callers) (mode : st.mode = .joining ids [] next)
    (all : JoinsAll Q.toRealized g) : ∀ i ∈ ids, ((Strands.strandAt m.strands i).bind (·.resultTo)).isNone = true := by
  rcases ((reached_strands reach.1 reach.2.2.1).2.2 st (List.mem_of_find?_eq_some found)).mode with run |
    ⟨g', rest', ids', next', frames', mode', joins⟩ | ⟨_, _, _, _, _, _, _, mode', _⟩ | ⟨_, _, _, _, _, _, _, mode'⟩
  · cases mode.symm.trans run
  · cases mode.symm.trans mode'
    obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans frames')
    obtain ⟨fn, j, b, node, point, body, atNode, _, kind, _⟩ := joins
    rcases kind with ⟨_, none_⟩ | ⟨name, i, y, last, _⟩
    · exact none_
    · cases (all fn j b node point body atNode).symm.trans last
  · cases mode.symm.trans mode'
  · cases mode.symm.trans mode'

/-- From the machine where the strand began waiting through a machine at
which it still waits, its record and what it can read are unchanged. -/
structure Waiting (x : Machine P) (later : List (Machine P)) (s : StrandId) (st : Strand P)
    (y : Machine P) (before : List (Machine P)) : Prop where
  found : y.strand? s = some st
  during : ∀ n rest, (n :: rest) <:+ (y :: before) → later.length ≤ rest.length → n.strand? s = some st
  same : SameOn (Readable ActOrder.machine.home s st.holding) x.store y.store
  trace : ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s st.holding) e

theorem Waiting.first {x : Machine P} {later : List (Machine P)} (found : x.strand? s = some st) :
    Waiting x later s st x later := by
  refine ⟨found, ?_, .refl _, [], by simp, fun _ h => by cases h⟩
  intro n rest sub size
  have len := sub.length_le
  simp only [List.length_cons] at len
  have eq := sub.eq_of_length (by simp only [List.length_cons]; omega)
  rw [(List.cons.inj eq).1]
  exact found

/-- Until the next arrival either the strand is waiting or its last step
just finished the join. The latter case exposes the machine before the step,
where a join of one context finds its result. -/
theorem wait_since
    {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (going : st.completed = false)
    (pend : st.pending = [])
    {ids : List StrandId} {next : P} (mode : st.mode = .joining ids [] next) {g : Frame P} {callers : List (Frame P)}
    (frames : st.frames = g :: callers) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → R.Landed y →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ¬ Ready n s { g with point := next }) →
      Waiting x later s st y before ∨
        ∃ z rest, before = z :: rest ∧ Waiting x later s st z rest ∧ R.run.StepFrom z s st y ∧
          Ready y s { g with point := next } := by
  have busy : st.frames ≠ [] := by
    rw [frames]
    exact List.cons_ne_nil _ _
  have away : ¬ st.atHost := fun ⟨_, _, _, _, _, at'⟩ => by cases mode.symm.trans at'
  intro before
  induction before with
  | nil =>
    intro y _ _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact .inl (Waiting.first found0)
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex lands sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact .inl (Waiting.first found0)
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have reached := newest_reached earlier
    have far : later.length ≤ before.length := by
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    obtain ⟨lands0, owned, run, after⟩ := lands.back reached step
    have waited := (ih y0 earlier lands0 shorter (running_of_stepAt step)
      fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))).resolve_right fun finished => by
        obtain ⟨_, _, _, _, _, ready⟩ := finished
        exact none_ y0 before (List.suffix_refl _) far ready
    have found := waited.found
    by_cases mine : from_ = .strand s
    · subst mine
      have hfrom := RootsLive.step_from lands reached found step
      obtain ⟨z, hz, run, stack, owes, _, active⟩ := join_resumes hfrom pend frames mode
      exact .inr ⟨y0, before, rfl, waited, hfrom, live, z, hz, active.trans going, owes, run, _, stack⟩
    have supplied := not_supplied (R := R.run) found away step
    have now := (record_kept owned found mine supplied step live).trans found
    obtain ⟨new, trace, apart⟩ := waited.trace
    obtain ⟨more, trace2, apart2⟩ := source_apart owned run after step live mine supplied found busy
    refine .inl ⟨now, ?_, waited.same.trans (source_keeps owned run after step mine supplied found busy),
      new ++ more, ?_, fun e he => ?_⟩
    · intro n rest sub' size
      rcases List.suffix_cons_iff.mp sub' with eq | shorter'
      · rw [(List.cons.inj eq).1]
        exact now
      · exact waited.during n rest shorter' size
    · rw [trace2, trace, Array.append_assoc]
      simp
    · exact (List.mem_append.mp he).elim (apart e) (apart2 e)

/-- From the machine `x`, at which a strand begins to wait for every context its
activation started, to a later one before which it did not run: it waits still,
or runs at the point the join goes on at. What it can read is the same, and no
reference there is ended or made. -/
theorem join_since_on {Q : SeqRun C P Ty} (home : Q.order.home = ActOrder.machine.home)
    {L : Machine P → List (Machine P) → Prop}
    (back : ∀ u v xs, Execution Q.code Q.env (v :: u :: xs) → L v (u :: xs) →
      ∃ src, stepAt Q.code Q.env u src = some v ∧ Q.Goes u src v ∧
        L u xs ∧ Q.Reached u ∧ Q.AgreedRun u ∧ Q.Edge u src v)
    {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (going : st.completed = false)
    (pend : st.pending = [])
    {ids : List StrandId} {next : P} (mode : st.mode = .joining ids [] next) {g : Frame P} {callers : List (Frame P)}
    (frames : st.frames = g :: callers) (all : JoinsAll Q.toRealized g) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution Q.code Q.env (y :: before) → L y before →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ¬ Ready n s { g with point := next }) →
      (∃ st', y.strand? s = some st' ∧ (st' = st ∨ st'.mode = .run ∧ st'.frames = { g with point := next } :: callers ∧
        st'.pending = [] ∧ st'.holding = st.holding ∧ st'.completed = false)) ∧
        SameOn (Readable Q.order.home s st.holding) x.store y.store ∧
        ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable Q.order.home s st.holding) e := by
  have busy : st.frames ≠ [] := by
    rw [frames]
    exact List.cons_ne_nil _ _
  have away : ¬ st.atHost := fun ⟨_, _, _, _, _, at'⟩ => by cases mode.symm.trans at'
  intro before
  induction before with
  | nil =>
    intro y _ _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact ⟨⟨st, found0, .inl rfl⟩, .refl _, [], by simp, fun _ h => by cases h⟩
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex lands sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact ⟨⟨st, found0, .inl rfl⟩, .refl _, [], by simp, fun _ h => by cases h⟩
    have earlier := (execution_tail ex).2
    obtain ⟨from_, step, goes, lands0, owned, agreed, after⟩ := back y0 y before ex lands
    obtain ⟨⟨st1, found, which⟩, same, new, trace, apart⟩ :=
      ih y0 earlier lands0 shorter (running_of_stepAt step) fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have far : later.length ≤ before.length := by
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    rcases which with rfl | ⟨run, stack, owes, _, open_⟩
    rotate_left
    · exact absurd ⟨running_of_stepAt step, st1, found, open_, owes, run, _, stack⟩
        (none_ y0 before (List.suffix_refl _) far)
    by_cases mine : from_ = .strand s
    · subst mine
      have fromStep : Q.StepFrom y0 s st1 y :=
        ⟨owned, agreed.agree, found, step, agreed.share, agreed, after, goes⟩
      obtain ⟨st2, found2, run2, frames2, pend2, holds, open2, same2, more, trace2, apart2⟩ :=
        join_ends fromStep pend frames mode (joins_free owned found frames mode all)
      rw [← home] at same2 apart2
      refine ⟨⟨st2, found2, .inr ⟨run2, frames2, pend2, holds, open2.trans going⟩⟩, same.trans same2, new ++ more, ?_,
        fun e he => ?_⟩
      · rw [trace2, trace, Array.append_assoc]
        simp
      · exact (List.mem_append.mp he).elim (apart e) (apart2 e)
    · have supplied := not_supplied (R := Q) found away step
      obtain ⟨more, trace2, apart2⟩ := source_apart owned agreed after goes live mine supplied found busy
      refine ⟨⟨st1, (record_kept owned found mine supplied step live).trans found, .inl rfl⟩,
        same.trans (source_keeps owned agreed after goes mine supplied found busy), new ++ more, ?_, fun e he => ?_⟩
      · rw [trace2, trace, Array.append_assoc]
        simp
      · exact (List.mem_append.mp he).elim (apart e) (apart2 e)

theorem join_since {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (going : st.completed = false)
    (pend : st.pending = [])
    {ids : List StrandId} {next : P} (mode : st.mode = .joining ids [] next) {g : Frame P} {callers : List (Frame P)}
    (frames : st.frames = g :: callers) (all : JoinsAll R g) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → R.Landed y →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ¬ Ready n s { g with point := next }) →
      (∃ st', y.strand? s = some st' ∧ (st' = st ∨ st'.mode = .run ∧ st'.frames = { g with point := next } :: callers ∧
        st'.pending = [] ∧ st'.holding = st.holding ∧ st'.completed = false)) ∧
        SameOn (Readable ActOrder.machine.home s st.holding) x.store y.store ∧
        ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s st.holding) e := by
  refine join_since_on (Q := R.run) (L := fun u _ => R.Landed u) rfl ?_ found0 going pend mode frames all
  intro u v xs ex landed
  obtain ⟨⟨src, step⟩, earlier⟩ := execution_tail ex
  exact ⟨src, step, step, landed.back (newest_reached earlier) step⟩

/-! ## How a row leaves its strand -/

/-- A row whose strand goes on in the activation with only cleanup left. -/
def GoesAtOnce : Control P → Prop
  | .goto _ | .scopeExit .. | .start .. | .create .. | .share .. | .input .. | .atomicEnd _ => True
  | .host _ _ waits _ _ _ => waits = false
  | _ => False

/-- After a row that goes on at once the strand runs in the activation. -/
theorem runs_after {c : C} {env : Env} {n n1 : Machine P} {g : Frame P} {store : Store} {events : List RowEvent}
    {control : Control P} (ready : Ready n s g) (running : n.strand? s = some st)
    (row : execRow st.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events control)
    (step : stepBy c env n s = some n1) (once : GoesAtOnce control) :
    ∃ st1 g1 callers, n1.strand? s = some st1 ∧ st1.mode = .run ∧ st1.frames = g1 :: callers ∧ g1.act = g.act ∧ CleanupOnly st1.pending := by
  obtain ⟨sid, mode, pending, callers, eff, N, es, raw, rfl⟩ := row_step ready running row step
  have plain : CleanupOnly st.pending := by rw [pending]; exact fun _ mem => by cases mem
  have kept : (n.afterRow s store events).strands = n.strands := Machine.afterRow_strands n s store events
  have self : ∀ {xs : List (Strand P)} {X : Strand P}, N.strands = Strands.setL xs X → Strands.strandAt xs s = some st →
      X.id = st.id → (commit N es).strand? s = some X := by
    intro xs X strands there id_
    show Strands.strandAt N.strands s = some X
    rw [strands]
    exact Strands.strandAt_setL_self there id_.symm
  have done : ∀ {X : Strand P} {g1 : Frame P}, N.strands = Strands.setL (n.afterRow s store events).strands X →
      X.id = st.id → X.mode = .run → X.frames = g1 :: callers → g1.act = g.act → CleanupOnly X.pending →
      ∃ st1 g1 callers, (commit N es).strand? s = some st1 ∧ st1.mode = .run ∧ st1.frames = g1 :: callers ∧
        g1.act = g.act ∧ CleanupOnly st1.pending := fun strands id_ run stack own owes =>
    ⟨_, _, callers, self strands (by rw [kept]; exact running) id_, run, stack, own, owes⟩
  cases control with
  | goto next => exact done (Strands.goto_strands raw) rfl mode rfl rfl plain
  | scopeExit ends rel next =>
    refine done (ReplaySteps.scopeExit_exact raw) rfl mode rfl rfl ?_
    intro a mem
    rcases List.mem_append.mp mem with old | new
    · exact plain a old
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp new
    trivial
  | create kind walk value dest next => exact done (Strands.ctlCreate_strands raw) rfl mode rfl rfl plain
  | share o dest next => exact done (Strands.ctlShare_strands raw) rfl mode rfl rfl plain
  | input dest next => exact done (Strands.ctlInput_strands raw) rfl mode rfl rfl plain
  | atomicEnd next =>
    obtain ⟨_, _, completed, strands⟩ := ReplaySteps.atomicEnd_pend raw
    refine done strands rfl mode rfl rfl ?_
    intro a mem
    rcases List.mem_append.mp mem with new | old
    · cases a with
      | drop a => exact (ReplaySteps.complete_noDrop _ completed a new).elim
      | release _ _ => trivial
      | endOfLife o r =>
        cases r with
        | none => rfl
        | some p => exact (OwedReceivers.completeReceiver completed o p new).elim
    · exact plain a old
  | host name args waits dest writes next =>
    obtain ⟨_, strands, same⟩ := Strands.ctlHost_strands raw
    rcases same with ⟨_, rfl⟩ | ⟨waits', _⟩
    · exact done strands rfl mode rfl rfl plain
    · rw [show waits = false from once] at waits'
      cases waits'
  | start entry args dest next walk =>
    obtain ⟨S, strands, _⟩ := Strands.start_strands raw
    exact ⟨_, _, callers, self strands (by rw [kept]; exact Strands.strandAt_append_some running) rfl, mode, rfl, rfl, plain⟩
  | _ => exact once.elim

/-- The step of a row that joins every context the activation started: its
strand waits at the row's point. -/
theorem waits_after {c : C} {env : Env} {n n1 : Machine P} {g : Frame P} {store : Store} {events : List RowEvent}
    {next : P} (ready : Ready n s g) (running : n.strand? s = some st)
    (row : execRow st.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.join next))
    (step : stepBy c env n s = some n1) :
    ∃ st1 callers, n1.strand? s = some st1 ∧ st1.mode = .joining g.children [] next ∧
      st1.frames = { g with children := [] } :: callers ∧ st1.pending = [] ∧ st1.completed = false := by
  obtain ⟨_, _, there0, going, _⟩ := id ready
  obtain rfl := Option.some.inj (running.symm.trans there0)
  obtain ⟨sid, _, pending, callers, eff, N, es, raw, rfl⟩ := row_step ready running row step
  have strands := Strands.join_strands raw
  rw [Machine.afterRow_strands] at strands
  have there := Strands.strandAt_setL_self (xs := n.strands) (i := s) (y := st) (st := { st with
    steps := st.steps + 1, mode := .joining g.children [] next, frames := { g with children := [] } :: callers })
    running rfl
  rw [← strands] at there
  exact ⟨_, callers, there, rfl, rfl, pending, going⟩

/-- The node of a row that joins every started context ends with that join. -/
theorem joinsAll_on {Q : SeqRun C P Ty} {g : Frame P} (reach : Q.Reached m)
    (active : Q.idle g.point = false) (calm : Q.Calm m) (ready : Ready m s g) (running : m.strand? s = some st)
    {store : Store} {events : List RowEvent} {next : P} (row : Q.toRealized.result m st g = .ok store events (.join next)) : JoinsAll Q.toRealized g := by
  obtain ⟨live, z, hz, going, pending, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (running.symm.trans hz)
  obtain ⟨fn, j, b, node, a, out, at'⟩ :=
    SharesKept.at_of reach ⟨⟨reach.2.2.1, active, calm⟩, live, running, pending, mode, callers, frames⟩ row
  have last : node.evs.getLast? = some Ev.join := by
    have control := at'.control
    unfold controlMatches at control
    generalize nodeReleases (ctxAt Q.tc (Q.pr fn) b j) a node.evs = pair at control
    obtain ⟨rels, ends⟩ := pair
    cases last : node.evs.getLast? with
    | none => simp [last] at control
    | some e =>
      cases e with
      | join => rfl
      | _ => simp [last] at control
  intro fn' j' b' node' point body atNode
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at'.point.symm.trans point))
  obtain rfl := Option.some.inj (at'.body.symm.trans body)
  obtain rfl := Option.some.inj (at'.atNode.symm.trans atNode)
  exact last

theorem joinsAll_of {g : Frame P} (reach : R.run.Reached m) (ready : Ready m s g) (running : m.strand? s = some st)
    {store : Store} {events : List RowEvent} {next : P} (row : R.result m st g = .ok store events (.join next)) : JoinsAll R g := by
  exact joinsAll_on (Q := R.run) (g := g) reach rfl (Realized.run_calm (R := R)) ready running row

end Machines
end DescribeProof.Arrivals
end Kernel
