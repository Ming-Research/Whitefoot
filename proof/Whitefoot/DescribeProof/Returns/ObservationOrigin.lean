module

public import Whitefoot.OwnProofs.StartBegun
public import Whitefoot.DescribeProof.ClauseReads.Begins
public import Whitefoot.DescribeProof.ClauseReads.Replaced
public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows

/-!
# Starting a descriptor comparison in the declaring activation

Retain the actual entry store and frame depth. The permissions of the
call that created this activation can cover more than its own row.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open CallWrites

section
variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {m n : Machine P} {w : Ongoing R.run}

def rowChoices (w : Ongoing R.run) (s : Store) : Ongoing R.run :=
  { w with chosen := fun q => q ∈ writeEntryPlaces s w.body w.call.act }

/-- At entry there are no younger frames and no pending host writes. -/
theorem at_row_choices {before : Store} {args : List (String × Held)} (begun : ReadyArgs w m before args) :
    (rowChoices w m.store).At m := by
  obtain ⟨st, f, run, here⟩ := begun.running
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨above, g, shape, act, _, _, held⟩ := begun.under.parts run.2.2.1
  have order := StackOrder.activationOrder begun.reached (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at shape order
  obtain ⟨_, _, _, only⟩ := front_order shape order
  obtain ⟨rfl, rfl⟩ := only (here.trans act.symm)
  obtain ⟨_, rfl⟩ := List.cons.inj shape
  refine ⟨begun.under.body, ⟨within_writes, begun.under.live.2⟩, begun.under.depth, begun.under.drops,
    st, [], f, run.2.2.1, stack, here, (fun _ empty => by cases empty), held, ?_⟩
  intro k d ws p v mode
  rw [run.2.2.2.2.1] at mode
  cases mode

/-- The comparison needs the ready entry and its path to the call,
independently of the valuation selected by the symbolic trace. -/
structure ObservationOrigin (w : Ongoing R.run) (m n : Machine P) (base : Place) : Prop where
  during : w.At m
  chosen : ∀ q, w.chosen q → q ∈ writeEntryPlaces m.store w.body w.call.act
  running : ∃ st f, RunningFrame R.code R.env m w.call.strand st f ∧ f.act = w.call.act
  first : w.first.val = R.run.order.rank w.call.act
  old : w.Old base.root
  path : ReachesAbove R.code R.env w.call.strand w.call.depth m n

theorem origin_of_ready {before : Store} {args : List (String × Held)} (begun : ReadyArgs w m before args)
    {x : String} {base : Place} {ks : List Place}
    (root : m.store.root? (.binding w.call.act (entryName x)) = some (.ref base ks))
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (ordinary : base.root.isFrozen = false) :
    ObservationOrigin (rowChoices w m.store) m n base := by
  obtain ⟨st, f, run, here⟩ := begun.running
  have during := at_row_choices begun
  have old := during.passed_old begun.first begun.reached run here root (ts := [base]) rfl
  exact ⟨during, fun _ h => h, ⟨st, f, ⟨Realized.run_at.mp run.1, run.2⟩, here⟩, begun.first,
    (old.1 base List.mem_cons_self).resolve_left (by rw [ordinary]; exact Bool.false_ne_true), path⟩

/-- At the next ready row of this activation the same lower frames
determine its depth, and the running node belongs to the saved body. -/
theorem ready_of_path (during : w.At m) (first : R.run.At m)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n)
    (reach : R.run.Reached n) {f : Frame P} (ready : Ready n w.call.strand f) (here : f.act = w.call.act) :
    w.At n ∧ (∃ j, R.nodeOf f.point = some (w.call.fn, j)) ∧
      ∃ st, n.strand? w.call.strand = some st ∧ st.frames = f :: w.below := by
  obtain ⟨live, st, found, _, _, _, callers, stack⟩ := ready
  obtain ⟨k, le, now⟩ := during.along first (Realized.run_passesAbove.mpr path) reach
  obtain ⟨above, g, shape, act, point, _⟩ := now.parts found
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some found)
  rw [stack] at shape order
  have upper := (front_order shape order).2.2.1
  rw [act, here] at upper
  obtain rfl : k = w.call.act.2 := by
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact absurd (w.rising _ k (Nat.le_refl _) lt) (Nat.not_lt.mpr upper)
    · exact eq.symm
  obtain ⟨_, _, _, only⟩ := front_order shape order
  obtain ⟨rfl, rfl⟩ := only (here.trans act.symm)
  obtain ⟨_, rfl⟩ := List.cons.inj shape
  exact ⟨now, point, st, found, stack⟩

theorem ObservationOrigin.ready {base : Place} (origin : ObservationOrigin w m n base)
    (reach : R.run.Reached n) {f : Frame P} (ready : Ready n w.call.strand f) (here : f.act = w.call.act) :
    w.At n ∧ (∃ j, R.nodeOf f.point = some (w.call.fn, j)) ∧
      ∃ st, n.strand? w.call.strand = some st ∧ st.frames = f :: w.below := by
  obtain ⟨_, _, first, _⟩ := origin.running
  exact ready_of_path origin.during (Realized.run_at.mpr first.1) origin.path reach ready here

end

open DescribeProof ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- An entry reference rules out a started strand. The other origins
supply the same saved store that the reading assigns to this activation. -/
theorem begun_at_ready {n : Machine SourcePt} {prior : List (Machine SourcePt)}
    (runs : RunsAt w permits src env start received n)
    (ex : Execution (R.started src start received) env (n :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready n s f)
    {x : String} {cap : Held} (ref : ∀ u, cap ≠ .owned u)
    (root : (R.reading src n prior s f).entry.root? (.binding f.act (entryName x)) = some cap) :
    ∃ W : Ongoing (w.realized src env start received).run, ∃ m earlier,
      Begins (n :: prior) s f.act m earlier ∧ (R.reading src n prior s f).entry = m.store ∧
      W.call.strand = s ∧ W.call.act = f.act ∧ (∃ store args, Kernel.CallWrites.ReadyArgs W m store args) ∧
      ReachesAbove (R.started src start received) env W.call.strand W.call.depth m n := by
  have all : ∀ k l, (k :: l) <:+ (n :: prior) → (w.realized src env start received).run.Reached k ∧
      (w.realized src env start received).run.AgreedRun k := fun k l sub => (runs.suffix ex sub).owned
  obtain ⟨live, st, found, _, pending, _, rest, frames⟩ := id ready
  have origin := began (R := w.realized src env start received) prior n ex
    (fun _ _ sub => never_overlaps (runs.toLandsAt.earlier ex sub)) all live found (pre := []) frames
  have origin := origin.resolve_right (fun wait => wait.2.1 pending)
  cases origin with
  | started begins owned =>
    rw [entry_begins runs.toLandsAt ex ready begins] at root
    obtain ⟨_, eq⟩ := owned _ _ root
    exact False.elim (ref _ eq)
  | first begins strand act depth path =>
    subst s
    have saved := entry_begins runs.toLandsAt ex ready begins
    rw [depth] at path
    have initial := runs.source.earlier (Realized.run_at.mpr (.refl _)) (Realized.run_passes.mpr runs.reaches)
    obtain ⟨b, body, _⟩ := initial.2.2.2.2.2
    have begun := start_begun initial body
    refine ⟨_, _, _, begins, saved, ?_, ?_, ⟨_, _, begun.ready⟩, path⟩
    · rfl
    · exact act.symm
  | @replaced n₁ earlier y g below sub cleared now stack strand act depth path =>
    subst s
    rw [depth] at path
    obtain ⟨begins, _, _, _, _, _, _, _, _, _, rest₁, _, _, _, _, _, frames₁, _, _, begun, _⟩ :=
      clearing_checked (runs.suffix ex sub) (execution_suffix _ n₁ earlier ex sub) cleared now
    have erest : rest₁ = below := (List.cons.inj (frames₁.symm.trans stack)).2
    subst rest₁
    have begins : Begins (n :: prior) y.id f.act n₁ earlier :=
      ⟨begins.sub.trans sub, ⟨g, now, act.symm⟩, by rw [act]; exact begins.first⟩
    have saved := entry_begins runs.toLandsAt ex ready begins
    refine ⟨_, _, _, begins, saved, ?_, ?_, ⟨_, _, begun⟩, path⟩
    · rfl
    · exact act.symm
  | called begins from_ pending mode stack row act depth path =>
    have saved := entry_begins runs.toLandsAt ex ready begins
    rw [depth] at path
    obtain ⟨fn, j, b, node, e, fa, ws, cb, boundary, point, caller, atNode, last, called, _, body, _⟩ :=
      call_sides runs.static from_.1 from_.2.2.2.2.2.1 (Realized.run_running.mp (SharesKept.running_of from_ pending mode stack)) stack row
    obtain ⟨pos, begun, _⟩ :=
      call_checked from_ (runs.source.earlier from_.next_reached.2.2.1 (CallScope.reaches_of_above (Realized.run_passesAbove.mpr path)))
        pending mode stack row point caller atNode last called body
    refine ⟨_, _, _, begins, saved, ?_, ?_, ⟨_, _, begun.ready⟩, path⟩
    · rfl
    · exact act.symm

theorem origin_at_ready {n : Machine SourcePt} {prior : List (Machine SourcePt)}
    (runs : RunsAt w permits src env start received n)
    (ex : Execution (R.started src start received) env (n :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready n s f)
    {x : String} {base : Place} {ks : List Place}
    (root : (R.reading src n prior s f).entry.root? (.binding f.act (entryName x)) = some (.ref base ks)) :
    ∃ W : Ongoing (w.realized src env start received).run, ∃ m earlier,
      Begins (n :: prior) s f.act m earlier ∧ (R.reading src n prior s f).entry = m.store ∧
      W.call.strand = s ∧ W.call.act = f.act ∧ ObservationOrigin W m n base := by
  obtain ⟨W, first, before, begins, saved, sid, act, ⟨_, _, begun⟩, path⟩ :=
    begun_at_ready runs ex ready (cap := .ref base ks) (by intro u eq; cases eq) root
  rw [saved, ← act] at root
  exact ⟨rowChoices W first.store, first, before, begins, saved, sid, act, origin_of_ready begun root path
    (((runs.frozenUnread _ (Realized.run_at.mp begun.reached.2.2.1)).1.roots root rfl).1 base List.mem_cons_self)⟩

/-- Restrict the actual history twice, first to the earlier return
and then to the machine that made its call. No valuation is changed. -/
theorem origin_at_call {m now made : Machine SourcePt} {ms prior earlier : List (Machine SourcePt)}
    (lands : LandsAt w permits src env start received m)
    (so : DescribedSoFar (R := R) src env start received m ms)
    (sub : (now :: prior) <:+ (m :: ms))
    {s : StrandId} {act : ActId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s act made earlier f strand store events ctl)
    {x : String} {base : Place} {ks : List Place}
    (root : (R.reading src made earlier s f).entry.root? (.binding act (entryName x)) = some (.ref base ks)) :
    ∃ W : Ongoing (w.realized src env start received).run, ∃ first before,
      Begins (made :: earlier) s act first before ∧ (R.reading src made earlier s f).entry = first.store ∧
      W.call.strand = s ∧ W.call.act = act ∧ ObservationOrigin W first made base ∧
      strand.frames = f :: W.below ∧ ∃ j, w.nodeOf f.point = some (W.call.fn, j) := by
  have tail : prior <:+ ms := List.suffix_of_suffix_length_le
    ((List.suffix_cons _ _).trans sub) (List.suffix_cons _ _) (by
      have := sub.length_le
      simpa only [List.length_cons, Nat.succ_le_succ_iff] using this)
  have atCall := row.before.trans tail
  have runs := lands.earlier so.execution atCall
  have own := (Others.read_ready runs.toLandsAt row.ready).symm.trans row.own
  rw [← own] at root
  obtain ⟨W, first, before, begins, saved, sid, id, origin⟩ := origin_at_ready runs
    (execution_suffix _ made earlier so.execution (atCall.trans (List.suffix_cons _ _))) row.ready root
  obtain ⟨_, point, st, found, stack⟩ := origin.ready runs.source (f := f) (by rw [sid]; exact row.ready) id.symm
  rw [sid] at found
  obtain rfl := Option.some.inj (found.symm.trans row.running)
  rw [← own]
  exact ⟨W, first, before, begins, saved, sid, id, origin, stack, point⟩

open FormsProof

/-- The independent description at the calling machine identifies the
entry node. Only its function is used, never its choice of inputs. -/
theorem body_eq_of_entry {m made first : Machine SourcePt} {prior earlier before : List (Machine SourcePt)}
    {W : Ongoing (w.realized src env start received).run}
    (during : W.At first)
    (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (sub : (made :: earlier) <:+ prior)
    (begins : Begins (made :: earlier) W.call.strand W.call.act first before)
    {f : Frame SourcePt} (ready : Ready made W.call.strand f) (own : f.readAct = W.call.act)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    {body : Body R.BodyTy} (row : FnRow R w src g body) : W.body = body := by
  have past := soFar_before so sub
  have runs := h.runsAt free (newest_reached past.execution)
  have source : R.InSource src f.point := by
    rw [SPt.of_plain (Others.ready_plain runs ready)] at name
    change f.point.fn = g.name at name
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [name, Formed.found_fn h.reads hg]
    rfl
  obtain ⟨_, trace, _⟩ := (so.before _ sub).1 _ _ ready source
  have know := FormalsApart.runsKnown covered acceptedCodeFormed h.static
  obtain ⟨⟨k, older, frame, _, began⟩, _⟩ := traced_places know h.accepts past.execution trace.traced (List.suffix_refl _)
  have same := same_first runs.toLandsAt past.execution
    (s := W.call.strand) (f := frame) (by rw [began.act_, own]; exact begins) began.sub began.ready began.first
  subst k
  obtain ⟨point, act, reach, i, j, b, _, _, _, _, node, _⟩ := began_row h covered free past began hg name
  obtain ⟨_, st, found, _, _, _, rest, stack⟩ := began.ready
  obtain ⟨above, other, shape, otherAct, ⟨index, loc⟩, _⟩ := during.parts found
  have reached := (h.runsAt free reach).source
  have order := StackOrder.activationOrder reached (List.mem_of_find?_eq_some found)
  rw [stack] at shape order
  obtain ⟨_, _, _, only⟩ := front_order shape order
  obtain ⟨rfl, rfl⟩ := only ((act.trans own).trans otherAct.symm)
  have atEntry : w.nodeOf.node (entryOf g) = some (W.call.fn, index) := by
    rw [← point]
    exact loc
  obtain ⟨_, _, _, _, _, _, entry, code, _⟩ := row
  have eq := (Prod.mk.inj (Option.some.inj (entry.symm.trans atEntry))).1
  rw [eq] at code
  have selected : (R.bodies src)[W.call.fn]? = some W.body := during.body
  exact Option.some.inj (selected.symm.trans code)

theorem ObservationOrigin.body_eq {m made first : Machine SourcePt} {prior earlier before : List (Machine SourcePt)}
    {W : Ongoing (w.realized src env start received).run} {base : Place}
    (origin : ObservationOrigin W first made base)
    (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (sub : (made :: earlier) <:+ prior)
    (begins : Begins (made :: earlier) W.call.strand W.call.act first before)
    {f : Frame SourcePt} (ready : Ready made W.call.strand f) (own : f.readAct = W.call.act)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    {body : Body R.BodyTy} (row : FnRow R w src g body) : W.body = body :=
  body_eq_of_entry origin.during h covered free so sub begins ready own hg name row

end Kernel.ReferentVersions
