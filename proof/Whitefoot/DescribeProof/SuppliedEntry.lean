import Whitefoot.CallProof.RowSources
import Whitefoot.ConcurrencyProof.StepReasons
import Whitefoot.DescribeProof.EntriesProof
import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.PointsLaid
import Whitefoot.OwnProofs.BegunFrames

/-!
# What a call or a start gives the library definition it enters (part L8, #2176)

`libraryEntered` gives the run of a library definition from its entry
(`LibraryRun`), and `suppliedEntriesMeet` proves `SuppliedEntriesMeet` from it. A frame that stands in no
function of the source stands in a definition the build supplies
(`library_frame`). Its activation was begun by the step of a call or a start
(`frames_began`), at a point of the same definition, since an activation is of
one function (`Laid.one_function`). The row of that step is the source's, and
what it passes meets the declaration's entry as it does a source function's
(`supplied_entry`), in the machine the step leads to.

`supplied_entry` speaks of the entry the given row created: its machine, strand,
frame, activation and store, and the instance that the row names. It is of a
call and of a start alike (`EntryRows.Entering`).

No part of this rests on the ownership views, or chapter 9's, having no node for
a point of a library definition.
-/

namespace Kernel

namespace CallProof

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- A frame stands at a point of the function its activation is of. Where that
function has no body, the activation is not the execution's first, and each frame
an earlier machine had of it stood at a point of that function too. -/
theorem Laid.one_function (laid : Laid prog c r) (paths : PathsResolveByStep prog r) (run : RunTo c env ms p)
    {y : Strand P} (hy : y ∈ (ms p).strands) {f : Frame P} (hf : f ∈ y.frames) :
    ∃ fn, At prog r f.point fn ∧ ((∃ fd, prog.fn? fn = some fd ∧ fd.body = none) →
      f.act ≠ (startFrame (P := P) c).act ∧
        ∀ i ≤ p, ∀ x ∈ (ms i).strands, ∀ g ∈ x.frames, g.act = f.act → At prog r g.point fn) := by
  obtain ⟨fn, at_, began⟩ := (laid.frames_known paths.selfTail run p (Nat.le_refl _) y hy).1 f hf
  refine ⟨fn, at_, fun ⟨fd, hfd, none_⟩ => ?_⟩
  have notFirst : f.act ≠ (startFrame (P := P) c).act := fun first => by
    obtain ⟨_, _, at₀⟩ := began.entry run first (Nat.le_refl _)
    obtain rfl := Option.some.inj (hfd.symm.trans at₀.fn)
    exact Option.some_ne_none _ (at₀.body.symm.trans none_)
  refine ⟨notFirst, fun i le x hx g hg same => ?_⟩
  obtain ⟨fn', at', began'⟩ := (laid.frames_known paths.selfTail run i le x hx).1 g hg
  rw [same] at began'
  have eq : fn = fn' := by
    rcases began.how with first | ⟨_, _, _, _, _, _, _, _, _, begins, _, _, _, lt, _⟩ |
        ⟨_, _, _, _, _, _, _, begins, _, _, _, lt⟩
    · exact absurd first notFirst
    · exact Began.same run begins lt began (Nat.le_refl _) began' le
    · exact Began.same run begins lt began (Nat.le_refl _) began' le
  rw [eq]
  exact at'

end CallProof

namespace DescribeProof

open ReadyArrivalsProof

section Steps

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- The machines of an execution, by their turns. -/
theorem turns_of {m : Machine P} {prior : List (Machine P)} (ex : Execution c env (m :: prior)) :
    ∃ ms : Nat → Machine P, RunTo c env ms prior.length ∧
      ∀ n later, (n :: later) <:+ (m :: prior) → later.length ≤ prior.length ∧ ms later.length = n := by
  refine ⟨fun i => ((fromStart (m :: prior))[i]?).getD m, ⟨?_, fun i lt => ?_⟩, fun n later sub => ⟨?_, ?_⟩⟩
  · show ((fromStart (m :: prior))[0]?).getD m = _
    rw [(execution_steps ex).1]
    rfl
  · have len : (fromStart (m :: prior)).length = prior.length + 1 := by simp [fromStart]
    have h0 := List.getElem?_eq_getElem (l := fromStart (m :: prior)) (i := i) (by omega)
    have h1 := List.getElem?_eq_getElem (l := fromStart (m :: prior)) (i := i + 1) (by omega)
    obtain ⟨src, step⟩ := (execution_steps ex).2 i _ _ h0 h1
    refine ⟨src, ?_⟩
    show stepAt c env (((fromStart (m :: prior))[i]?).getD m) src = some (((fromStart (m :: prior))[i + 1]?).getD m)
    rw [h0, h1]
    exact step
  · have le := sub.length_le
    simp only [List.length_cons] at le
    omega
  · obtain ⟨t, eq⟩ := sub
    show ((fromStart (m :: prior))[later.length]?).getD m = n
    rw [← eq, fromStart, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.getElem?_append_right (by simp)]
    simp

/-- An activation a step begins had no number before it. -/
theorem Began.fresh {m m' : Machine P} {s : StrandId} {g : Frame P} (h : Began c m m' s g) :
    ¬ FrameStep.Allocated m g.act := by
  cases h with
  | call => exact BegunFrames.call_unnumbered _
  | start => exact BegunFrames.start_unnumbered _

/-- The activation of each frame of a strand is the execution's first, or one an
earlier step began, whose frame executed a row next. In each machine since then a
strand has a frame of it. -/
theorem frames_began
    (noSite : ∀ n, Reaches c env (Machine.start c) n →
      ∀ {s st f callers store events ms cells next},
        ¬ RanRow c n s st f callers store events (.overlap ms cells next)) :
    ∀ (prior : List (Machine P)) (m : Machine P),
      (∀ n later, (n :: later) <:+ prior → ∀ {s st f callers store events entry args rel},
        ¬ RanRow c n s st f callers store events (.tail entry args rel)) →
      Execution c env (m :: prior) → m.ended = none →
      ∀ y ∈ m.strands, ∀ g ∈ y.frames, g.act = (startFrame (P := P) c).act ∨
        ∃ next made earlier s h, (next :: made :: earlier) <:+ (m :: prior) ∧ Ready next s h ∧
          Began c made next s h ∧ h.act = g.act ∧
          ∀ n later, (next :: made :: earlier) <:+ (n :: later) → (n :: later) <:+ (m :: prior) →
            ∃ x ∈ n.strands, ∃ k ∈ x.frames, k.act = g.act
  | [], m, _, ex, _, y, hy, g, hg => by
    have start : m = Machine.start c := ex
    rw [start] at hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    obtain rfl := List.mem_singleton.1 hg
    exact .inl rfl
  | m0 :: before, m, noTail, ex, live, y, hy, g, hg => by
    obtain ⟨⟨from_, step⟩, ex0⟩ := execution_tail ex
    have ih := frames_began noSite before m0
      (fun n later sub => noTail n later (sub.trans (List.suffix_cons _ _))) ex0 (running_of_stepAt step)
    have old : ∀ x ∈ m0.strands, ∀ k ∈ x.frames, k.act = g.act → g.act = (startFrame (P := P) c).act ∨
        ∃ next made earlier s h, (next :: made :: earlier) <:+ (m :: m0 :: before) ∧ Ready next s h ∧
          Began c made next s h ∧ h.act = g.act ∧
          ∀ n later, (next :: made :: earlier) <:+ (n :: later) → (n :: later) <:+ (m :: m0 :: before) →
            ∃ x ∈ n.strands, ∃ k ∈ x.frames, k.act = g.act := by
      intro x hx k hk act_
      rcases ih x hx k hk with first | ⟨next, made, earlier, s, h, sub, ready, began, eq, stays⟩
      · exact .inl (act_.symm.trans first)
      · refine .inr ⟨next, made, earlier, s, h, sub.trans (List.suffix_cons _ _), ready, began, eq.trans act_,
          fun n later since upTo => ?_⟩
        rcases List.suffix_cons_iff.1 upTo with eq | shorter
        · obtain ⟨rfl, _⟩ := List.cons.inj eq
          exact ⟨y, hy, g, hg, rfl⟩
        · obtain ⟨z, hz, l, hl, same⟩ := stays n later since shorter
          exact ⟨z, hz, l, hl, same.trans act_⟩
    rcases step_frames (noTail m0 before (List.suffix_refl _)) (noSite m0 (newest_reached ex0)) step y hy with
      ⟨x, hx, _, kept⟩ | ⟨h, below, frames, done, owes, mode, began, rest⟩
    · obtain ⟨k, hk, act_⟩ := kept g hg
      exact old x hx k hk act_
    · rw [frames] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · refine .inr ⟨m, m0, before, y.id, g, List.suffix_refl _,
          ready_of_mem (strandIds_nodup (newest_reached ex)) hy live done owes mode frames, began, rfl,
          fun n later since upTo => ?_⟩
        obtain ⟨rfl, _⟩ := List.cons.inj (upTo.eq_of_length_le since.length_le)
        exact ⟨y, hy, g, by rw [frames]; exact List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, _, k, hk, act_⟩ := rest g hg
        exact old x hx k hk act_

end Steps

namespace EntryRows

open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits}

/-- An activation that had no number in the machine before arrives for the first
time where its strand executes a row of it next. `plain` says that its point is
not one a site's member or a guard's call stands at. -/
theorem fresh_arrival {next made : Machine SourcePt} (h : LandsAt w permits src env entryStart received next)
    {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (next :: made :: earlier)) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready next s f) (plain : f.point.caller = none) (fresh : ¬ FrameStep.Allocated made f.act) :
    Reader.Arrives (next :: made :: earlier) s f ∧ R.lastPoint src (made :: earlier) s f = none := by
  obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
  have read := Others.read_ready h ready
  have missing : Others.recordOf R src (made :: earlier) s f.readAct = none := by
    cases found : Others.recordOf R src (made :: earlier) s f.readAct with
    | none => rfl
    | some r =>
      have old := EntryRecords.recorded_numbered (h.earlier ex (List.suffix_refl _)).toLandsAt older found
      rw [read] at old
      exact (fresh old).elim
  have changed : next.strand? s ≠ made.strand? s := by
    intro same
    have old := ready_of_same (running_of_stepAt step) ready same
    have present := Others.ready_recorded (R := R) (src := src) older old
    rw [missing] at present
    cases present
  obtain ⟨a, mem, strand, frame⟩ := stepArrives (newest_reached older) step ready changed
  have h0 : (fromStart (next :: made :: earlier))[earlier.length]? = some made := by
    have len : (fromStart (made :: earlier)).length = earlier.length + 1 := by simp [fromStart]
    rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
    exact fromStart_last made earlier
  have h1 : (fromStart (next :: made :: earlier))[earlier.length + 1]? = some next :=
    fromStart_last next (made :: earlier)
  refine ⟨⟨a, ?_, strand, frame, ?_, ?_⟩, ?_⟩
  · rw [← arrivalsAt_succ h0 h1] at mem
    exact mem
  · simp [SourcePt.callAct?, plain]
  · rintro ⟨_, _, _, there⟩
    exact Option.some_ne_none _ (there.symm.trans plain)
  · change (Others.recordOf R src (made :: earlier) s f.readAct).map (·.last) = none
    rw [missing]
    rfl

/-- What runs a library definition from an entry runs it from that entry at a
later machine, where the activation has a frame in it still. -/
theorem _root_.Kernel.SuppliedRuns.later {m₀ m m' : Machine SourcePt} {s₀ s s' : StrandId}
    {st₀ st st' : Strand SourcePt} {f₀ f f' : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (h : SuppliedRuns src env entryStart m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    (since : Reaches (R.code src) env m m')
    (runs : RunningFrom (R.code src) env (R.startOf src entryStart) m' s' st' f') (act : f'.act = f.act)
    (point : (R.layout src).supplied f'.point = some fn) :
    SuppliedRuns src env entryStart m₀ s₀ st₀ f₀ m' s' st' f' fn sig ty written :=
  ⟨h.began, h.entry, h.first, reaches_append h.since since, runs, act.trans h.act, point, h.declared, h.meets⟩

/-- Where a call passes a reference parameter a value, it passes it a reference. -/
theorem passArgs_reference : ∀ {ps : List (String × PassMode)} {hs : List Held} {xs : List (String × Held)},
    passArgs ps hs = .ok xs → ∀ {x : String} {mode : PassMode}, (x, mode) ∈ ps → mode ≠ .owned →
      ∃ v ts, (x, v) ∈ xs ∧ v.targets = some ts
  | [], [], _, _, _, _, mem, _ => by cases mem
  | [], _ :: _, _, h, _, _, _, _ => by cases h
  | _ :: _, [], _, h, _, _, _, _ => by cases h
  | (y, md) :: ps, w :: hs, xs, h, x, mode, mem, ne => by
    simp only [passArgs] at h
    cases ok : passArgs ps hs with
    | error why => simp [ok] at h
    | ok rest =>
      have head : xs = (y, w) :: rest ∧ (md ≠ .owned → w.targets.isSome = true) := by
        rw [ok] at h
        cases md <;> cases w <;> simp at h <;> subst h <;> simp [Held.targets]
      obtain ⟨rfl, refs⟩ := head
      rcases List.mem_cons.1 mem with eq | mem
      · cases eq
        obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 (refs ne)
        exact ⟨w, ts, List.mem_cons_self, targets⟩
      · obtain ⟨v, ts, hv, targets⟩ := passArgs_reference ok mem ne
        exact ⟨v, ts, List.mem_cons_of_mem _ hv, targets⟩

/-- A row that enters a library definition binds what the instance it names
declares (`CallTarget.Binds`). -/
theorem PassedTo.binds (accepts : R.Accepts src) (reads : R.Reads src) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {caller : StrandId} {g : Frame SourcePt} {st0 : Strand SourcePt} {store : Store}
    {events : List RowEvent} {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {inputs : SValuation → Prop} {a1 : ArrivalAt (R.setting src)} {values : SValuation → Prop}
    (passed : PassedTo R src made earlier caller g st0 store events c entry args st before info inputs a1 values)
    (plain : g.point.caller = none) :
    (∃ fd ∈ (R.source src).fns, entry = entryOf fd) ∨
      ∃ offset t, (R.params src).target g.point.fn offset = some t ∧ t.kind = .supplied entry ∧ t.Binds args := by
  have enters := passed.enters
  have ran := passed.ran
  have state := passed.state
  rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · have ran' := source_begins (ph := 0) plain (by exact fun no => no) ran
    obtain ⟨f, _, named, _, _, _, enters, _⟩ := EntryCalls.row_fired accepts reads plain state ran'
    rw [named]
    exact enters.bound
  · have ran' := source_begins (ph := 0) plain (by exact fun no => no) ran
    obtain ⟨f, _, named, _, _, _, enters, _⟩ := EntryCalls.row_fired accepts reads plain state ran'
    rw [named]
    exact enters.bound

/-- The bindings of an instance hold each reference parameter's argument at the
parameter and at the binding that keeps it (`entryName`). -/
theorem binds_references {t : CallTarget} {sig : EntrySig (R.setting src)} {args : List (String × Held)}
    (binds : t.Binds args) (names : sig.params.map (·.1) = t.params.map (·.1))
    (modes : sig.params.map (·.2.2) = t.params.map (·.2 != .owned)) {x : String} {ty : (R.setting src).Ty}
    (mem : (x, ty, true) ∈ sig.params) :
    ∃ v ts, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧ v.targets = some ts := by
  obtain ⟨hs, xs, passed, rfl⟩ := binds
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.1 mem
  have one := congrArg (fun l => l[i]?) names
  have two := congrArg (fun l => l[i]?) modes
  simp only [List.getElem?_map, at_, Option.map_some] at one two
  cases there : t.params[i]? with
  | none => simp [there] at one
  | some z =>
    obtain ⟨y, mode⟩ := z
    simp only [there, Option.map_some, Option.some.injEq] at one two
    subst one
    have ne : mode ≠ .owned := by
      rintro rfl
      simp at two
    have param := List.mem_of_getElem? there
    obtain ⟨v, ts, hv, targets⟩ := passArgs_reference passed param ne
    have listed : x ∈ referencesOf t.params :=
      List.mem_map.2 ⟨(x, mode), List.mem_filter.2 ⟨param, by simpa using ne⟩, rfl⟩
    exact ⟨v, ts, List.mem_append_left _ hv,
      List.mem_append_right _ (List.mem_map.2 ⟨(x, v), List.mem_filter.2 ⟨hv, List.contains_iff_mem.2 listed⟩, rfl⟩), targets⟩

/-- **The entry of a library definition that a caller's row created.** The row
`PassedTo` speaks of entered the definition at the point of the frame `f`, which
the strand `s` executes a row of next in the machine `m`, over the row's store
with the arguments bound (`Bound`). The row names an instance `t` whose
definition is entered at that point, and what the declaration of the instance
asks at its entry holds of the arrival there. -/
theorem supplied_entry (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    {m made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: made :: earlier))
    (selects : SelectsReferences R src env entryStart made earlier)
    (apart : EntryComparedApart R src env entryStart m (made :: earlier))
    {caller s : StrandId} {g f : Frame SourcePt} {st0 : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {args : List (String × Held)} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {inputs : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {values : SValuation → Prop} (bound : Bound m store f.act args)
    (passed : PassedTo R src made earlier caller g st0 store events c f.point args st before info inputs a1 values)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier caller g) inputs store f.point args a1 values)
    (ready : Ready m s f) (fresh : ¬ FrameStep.Allocated made f.act) (outside : ¬ R.InSource src f.point) :
    ∃ offset t strand sig ty written, (R.params src).target g.point.fn offset = some t ∧ t.kind = .supplied f.point ∧
      t.name = info.callee ∧ Signed R src f.point info sig ∧ m.strand? s = some strand ∧
      SuppliedRuns src env entryStart m s strand f m s strand f info.callee sig ty written := by
  obtain ⟨arrives, first⟩ := fresh_arrival (h.lands free ex) ex ready (Others.ready_plain (h.runsAt free (newest_reached ex)) ready) fresh
  rcases passed.names with ⟨g', hg', at_, _⟩ | ⟨offset, t, there, kind, named⟩
  · refine absurd ?_ outside
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [at_, (entry_point g').1]
    exact Option.isSome_iff_exists.2 ⟨g', found_fn h.reads hg'⟩
  obtain ⟨sig, ty, written, decl, entry, marked, signed⟩ := supplied_signed h.declarations passed.given there kind named
  obtain ⟨given, requires, invariants⟩ := passed_meets (h.lands free ex) ex selects bound passed gives ready arrives first signed
  have compared := apart (List.cons_ne_nil _ _) s f ready arrives first sig signed.signature.entersWith
  obtain ⟨live, strand, found, _, owes, mode, rest, frames⟩ := ready
  have runs : RunningFrom (R.code src) env (R.startOf src entryStart) m s strand f :=
    ⟨reaches_started.1 (newest_reached ex), live, found, owes, mode, rest, frames⟩
  refine ⟨offset, t, strand, sig, ty, written, there, kind, named, signed, found, runs, entry, marked, .refl _, runs, rfl,
    marked, decl, ?_⟩
  rw [← entry_reading ex arrives first]
  exact ⟨given, compared, requires, invariants⟩

/-- A frame that stands in no function of the source stands in a definition the
build supplies. Its activation is not the execution's first, and each frame an
earlier machine had of it stood in that definition. -/
theorem library_frame (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src entryStart received) env (m :: prior))
    {y : Strand SourcePt} (hy : y ∈ m.strands) {f : Frame SourcePt} (hf : f ∈ y.frames)
    (outside : ¬ R.InSource src f.point) :
    ∃ fn, (R.layout src).supplied f.point = some fn ∧
      f.act ≠ (startFrame (P := SourcePt) (R.started src entryStart received)).act ∧
      ∀ n later, (n :: later) <:+ (m :: prior) → Reaches (R.code src) env n m ∧
        ∀ x ∈ n.strands, ∀ g ∈ x.frames, g.act = f.act →
          (∃ name, (R.layout src).entry name = some g.point) → (R.layout src).supplied g.point = some fn := by
  letI := R.bodyTypes src
  have laid := points_laid h free
  obtain ⟨ms, turns, at_⟩ := turns_of ex
  have here := (at_ m prior (List.suffix_refl _)).2
  obtain ⟨fn, point, kept⟩ := laid.one_function h.paths turns (by rw [here]; exact hy) hf
  cases point with
  | node _ _ site _ =>
    have site : (R.layout src).site f.point = some (fn, _) := site
    exact absurd (h.placed.source _ (.inl (by rw [site]; rfl))) outside
  | ended last =>
    have last : w.memberEnd f.point = some fn := last
    exact absurd (h.placed.source _ (.inr (by rw [last]; rfl))) outside
  | supplied hf' hb _ marked =>
    obtain ⟨notFirst, kept⟩ := kept ⟨_, hf', hb⟩
    refine ⟨fn, marked, notFirst, fun n later sub => ?_⟩
    obtain ⟨le, now⟩ := at_ n later sub
    refine ⟨?_, fun x hx g hg same ⟨name, entry⟩ => ?_⟩
    · have path := turns.reaches le (Nat.le_refl _)
      rw [now, here] at path
      exact reaches_started.1 path
    · have there := kept _ le x (by rw [now]; exact hx) g hg same
      cases there with
      | node hf'' hb' _ _ =>
        obtain rfl := Option.some.inj (hf'.symm.trans hf'')
        rw [hb] at hb'
        cases hb'
      | ended last =>
        rw [(laid.members.2.2.1 name _ entry).2] at last
        cases last
      | supplied _ _ _ marked' => exact marked'

end EntryRows

end DescribeProof

/-- The run of a library definition that a frame of the machine `m` stands in,
from its entry in one of the machines `ms` of the execution to `m`: with
`SuppliedRuns`, the arguments its entry bound over the store of its caller's
row, and that each machine since has a frame of the activation. -/
structure LibraryRun (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (ms : List (Machine SourcePt))
    (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (m₀ : Machine SourcePt)
    (before : List (Machine SourcePt)) (s₀ : StrandId) (st₀ : Strand SourcePt) (f₀ : Frame SourcePt) (fn : String)
    (sig : EntrySig (R.setting src)) (ty : (R.setting src).Ty) (written : List (R.setting src).Ty) (store : Store)
    (args : List (String × Held)) : Prop where
  within : (m₀ :: before) <:+ ms
  /-- The step to `m₀` is the call's or the start's that began the activation. -/
  began : ∃ (received : start.Formed) (made : Machine SourcePt) (earlier : List (Machine SourcePt)),
    before = made :: earlier ∧ DescribeProof.Began (R.started src start received) made m₀ s₀ f₀
  run : SuppliedRuns src env start m₀ s₀ st₀ f₀ m s st f fn sig ty written
  bound : DescribeProof.EntryRows.Bound m₀ store f₀.act args
  /-- A reference parameter holds a reference, and so does the binding that keeps
  what it was passed. -/
  references : ∀ x xty, (x, xty, true) ∈ sig.params →
    ∃ v ts, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧ v.targets = some ts
  stays : ∀ n later, (m₀ :: before) <:+ (n :: later) → (n :: later) <:+ ms →
    ∃ y ∈ n.strands, ∃ g ∈ y.frames, g.act = f₀.act

/-- A frame that executes a row of no function of the source runs a library
definition from an entry of the execution (`LibraryRun`). -/
def LibraryEntered (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s st f, RunningFrom (R.code src) env (R.startOf src start) m s st f → ¬ R.InSource src f.point →
    ∃ m₀ before s₀ st₀ f₀ fn sig ty written store args,
      LibraryRun R src env start (m :: prior) m s st f m₀ before s₀ st₀ f₀ fn sig ty written store args

open DescribeProof DescribeProof.EntryRows in
/-- Each frame in a library definition was entered as its declaration asks, by a
step of the execution. -/
theorem libraryEntered : RowsPassArguments → EntryArgumentsApart → BeforeReads LibraryEntered := by
  intro passes apart covered formed typed others rows ways references R w permits src env entryStart received
    h free m prior so s st f run outside
  have run' := run
  obtain ⟨_, live, found, owes, mode, rest, frames⟩ := run'
  have mem := List.mem_of_find?_eq_some found
  have top : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  obtain ⟨fn, marked, notFirst, kept⟩ := library_frame h free so.execution mem top outside
  rcases frames_began (fun n path => never_overlaps (h.runsAt free path)) prior m
      (fun n later sub => by
        intro _ _ _ _ _ _ _ _ _ row
        have there := newest_reached (execution_suffix _ n later so.execution (sub.trans (List.suffix_cons _ _)))
        exact source_never_tails (h.runsAt free there) covered (so.before _ sub) row
          (row_source h free there row id (by intro _ eq; cases eq)))
      so.execution live st mem f top with first | ⟨next, made, earlier, t, g, sub, ready, began, same, stays⟩
  · exact absurd first notFirst
  have so' : DescribedSoFar (R := R) src env entryStart received next (made :: earlier) := by
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · injection eq with e₁ e₂
      subst e₁ e₂
      exact so
    · exact soFar_before so shorter
  have before := soFar_before so' (List.suffix_refl _)
  have calls := (rows covered formed typed others R w permits src env entryStart received h free made earlier
    before).calls
  obtain ⟨caller, k, st0, store, events, c, args, st1, acts, info, inputs, a1, values, bound, passed⟩ :=
    began_with (h.lands free so'.execution) covered so' calls
      (fun row enters => enters_source h free (newest_reached before.execution) row enters) began
  obtain ⟨since, points⟩ := kept next (made :: earlier) sub
  obtain ⟨_, x, foundx, _, _, _, restx, framesx⟩ := id ready
  have markedg := points x (List.mem_of_find?_eq_some foundx) g (by rw [framesx]; exact List.mem_cons_self) same (by
    rcases passed.names with ⟨g', hg', eq, _⟩ | ⟨offset, t, there, kind, _⟩
    · exact ⟨g'.name, by rw [eq]; exact h.placed.entries g' hg'⟩
    · obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
      exact ⟨_, (agrees.entered _ kind).1⟩)
  have gives := passes covered formed typed others rows R w permits src env entryStart received h free made earlier
    before (so'.before _ (List.suffix_refl _)) caller k st0 passed.ready passed.found st1 acts info inputs
    passed.state passed.owed passed.traced store events c g.point args passed.ran passed.enters a1 values passed.taken
  obtain ⟨_, _, strand, sig, ty, written, _, _, _, _, _, runs⟩ := supplied_entry h free so'.execution
    (references covered formed ways R w permits src env entryStart received h free made earlier before)
    (apart passes covered formed typed others rows ways references R w permits src env entryStart received h free
      next (made :: earlier) so') bound passed gives ready began.fresh
    (h.placed.supplied _ (by rw [markedg]; rfl))
  obtain rfl := Option.some.inj (markedg.symm.trans runs.first)
  have entered := runs.later since run same.symm marked
  refine ⟨next, made :: earlier, t, strand, g, _, sig, ty, written, store, args, sub,
    ⟨received, made, earlier, rfl, began⟩, entered, bound,
    fun x xty param => ?_, fun n later since upTo => ?_⟩
  · rcases passed.binds h.accepts h.reads
        (Others.ready_plain (h.runsAt free (newest_reached before.execution)) passed.ready) with
      ⟨g', hg', eq⟩ | ⟨offset, t', there, kind, binds⟩
    · refine absurd ?_ (h.placed.supplied _ (by rw [markedg]; rfl))
      show ((R.source src).fn? g.point.fn).isSome = true
      rw [eq, (entry_point g').1]
      exact Option.isSome_iff_exists.2 ⟨g', found_fn h.reads hg'⟩
    · obtain ⟨sig', ty', written', _, decl, _, agrees⟩ := h.declarations _ _ _ there
      rw [← Option.some.inj (runs.first.symm.trans (agrees.entered _ kind).2.1)] at decl
      cases decl.symm.trans runs.declared
      exact binds_references binds agrees.params.1 agrees.modes param
  · obtain ⟨y, hy, k, hk, eq⟩ := stays n later since upTo
    exact ⟨y, hy, k, hk, eq.trans same.symm⟩

open DescribeProof DescribeProof.EntryRows in
/-- Each frame in a library definition was entered as its declaration asks, and a
strand that is stuck in one for a reason of an operation's is at a row. -/
theorem suppliedEntriesMeet : SuppliedEntriesMeet := by
  intro passes apart covered formed typed others rows ways references R w permits src env entryStart received
    h free m prior so
  have reach := newest_reached so.execution
  have reach' : Reaches (R.code src) env (R.startOf src entryStart) m := reaches_started.1 reach
  refine ⟨fun s st f run outside => ?_, fun s why notSource stop owner => ?_⟩
  · obtain ⟨m₀, _, s₀, st₀, f₀, fn, sig, ty, written, _, _, entered⟩ :=
      libraryEntered passes apart covered formed typed others rows ways references R w permits src env entryStart received
        h free m prior so s st f run outside
    exact ⟨m₀, s₀, st₀, f₀, fn, sig, ty, written, entered.run⟩
  · rcases StepReasons.stop_operations stop owner with
      ⟨f, st, ready, found, _⟩ | ⟨st, o, header, seen, next, found, _, _, mode, _, test⟩
    · obtain ⟨live, st', found', _, owes, mode, rest, frames⟩ := ready
      obtain rfl := Option.some.inj (found'.symm.trans found)
      refine ⟨st', f, ⟨reach', live, found, owes, mode, rest, frames⟩, fun source => notSource ?_⟩
      intro st₁ f₁ rest₁ found₁ frames₁
      obtain rfl := Option.some.inj (found.symm.trans found₁)
      rw [frames] at frames₁
      injection frames₁ with same _
      rw [← same]
      exact source
    · refine absurd owner ?_
      have running : ∃ f rest, st.frames = f :: rest ∧ ¬ R.InSource src f.point := Classical.byContradiction fun no =>
        notSource fun st₁ f₁ rest₁ found₁ frames₁ => by
          obtain rfl := Option.some.inj (found.symm.trans found₁)
          exact Classical.byContradiction fun outside => no ⟨f₁, rest₁, frames₁, outside⟩
      obtain ⟨f, rest, frames, outside⟩ := running
      obtain ⟨fn, marked, _⟩ := library_frame h free so.execution (List.mem_of_find?_eq_some found)
        (by rw [frames]; exact List.mem_cons_self) outside
      exact h.guards m s st f rest fn o header seen next reach' found frames marked mode why test

end Kernel
