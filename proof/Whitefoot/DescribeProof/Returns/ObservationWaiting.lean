module

public import Whitefoot.DescribeProof.Returns.ObservationBody
public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.OwnProofs.ConstantsKept

/-!
# Waiting for a host operation

The caller cannot have returned before the recorded production.
At the call its control is a host call. A later return would give a
later ready row of the very activation that made the call.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open CallWrites DescribeProof DescribeProof.RootsLive

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {now made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
  {W : Ongoing (w.realized src env start received).run}
  {f : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt}

private theorem until_next_row (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (during : W.At made)
    (row : CallRow R src prior W.call.strand W.call.act made earlier f strand store events ctl)
    (other : ∀ rs, ctl ≠ .ret rs) (keeps : ∀ entry args rel, ctl ≠ .tail entry args rel) :
    ∀ (later : List (Machine SourcePt)) (n : Machine SourcePt), (n :: later) <:+ prior →
      (made :: earlier) <:+ (n :: later) →
      ReachesAbove (R.started src start received) env W.call.strand W.call.depth made n ∧ W.At n := by
  intro later
  induction later with
  | nil =>
    intro n _ sub
    rcases List.suffix_cons_iff.mp sub with eq | smaller
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨.refl _, during⟩
    exact absurd (List.suffix_nil.mp smaller) (List.cons_ne_nil _ _)
  | cons m before ih =>
    intro n sub older
    rcases List.suffix_cons_iff.mp older with eq | smaller
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨.refl _, during⟩
    have priorM := (List.suffix_cons _ _).trans sub
    obtain ⟨path, atM⟩ := ih m priorM smaller
    have prev := lands.earlier ex priorM
    have next := lands.earlier ex sub
    have run := execution_suffix _ n _ ex (sub.trans (List.suffix_cons _ _))
    obtain ⟨⟨source, step⟩, _⟩ := execution_tail run
    -- A row of this activation at `m` is the call's own.
    have own : ∀ {st : Strand SourcePt} {g : Frame SourcePt}, m.strand? W.call.strand = some st → st.pending = [] →
        st.mode = .run → st.frames = g :: W.below → g.act = W.call.act → ∀ {u evs c},
        (w.realized src env start received).result m st g = .ok u evs c → ctl = c := by
      intro st g found pending mode stack act u evs c res
      rcases List.suffix_cons_iff.mp smaller with eq | between
      · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        obtain rfl := Option.some.inj (row.running.symm.trans found)
        obtain ⟨_, y, lookup, _, _, _, _, frames⟩ := row.ready
        obtain rfl := Option.some.inj (row.running.symm.trans lookup)
        obtain rfl := (List.cons.inj (frames.symm.trans stack)).1
        exact (RowResult.ok.inj (row.row.symm.trans res)).2.2
      have ready := ClauseReads.ready_of_running (c := R.started src start received) (env := env)
        (m := m) (st := st) (s := W.call.strand) (f := g)
        ⟨prev.reaches, Kernel.live_of_step step, found, pending, mode, _, stack⟩
      exact (row.last m before priorM between.length_le g
        ((Others.read_ready prev.toLandsAt ready).trans act) ready).elim
    have edge := next.source.edge prev.source.2.2.1 step
    rcases call_goes prev.source atM edge step with deep |
        ⟨st, g, u, evs, out, from_, pending, mode, stack, ret⟩
    · refine ⟨above_append path step deep, ?_⟩
      rcases atM.advance prev.source edge step deep with kept | ⟨_, _, _, _, _, _, transfer, _⟩
      · exact kept
      obtain ⟨_, rfl, g, _, _, _, _, _, stack, act, run, tail⟩ := transfer
      exact (keeps _ _ _ (own run.2.2.1 run.2.2.2.1 run.2.2.2.2.1 stack act tail)).elim
    have found := from_.2.2.1
    obtain ⟨above, k, shape, act, _⟩ := atM.parts found
    have len := congrArg List.length (stack.symm.trans shape)
    simp only [List.length_cons, List.length_append] at len
    have empty : above = [] := List.length_eq_zero_iff.mp (by omega)
    subst above
    have eq : g = k := (List.cons.inj (stack.symm.trans shape)).1
    subst k
    exact (other out (own found pending mode stack act ret)).elim

theorem support_waiting {base c : Place} {j : Nat} {b : R.BodyTy} {first atEnd : Machine SourcePt}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (origin : ObservationOrigin W first made base) (h : SupportWindow W c j b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (addr : RowEdit.addressTy (R.cells src) first.store
      ((w.realized src env start received).run.rootTy W.below first.store) c = some b)
    {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : SourcePt}
    {v : Held} {values : List Held}
    (row : CallRow R src prior W.call.strand W.call.act made earlier f strand store events
      (.host fn args true dest writes next))
    (wrote : HostWrote (now :: prior) W.call.strand made earlier f strand store events
      fn args true dest writes next v values atEnd) :
    ownedAt atEnd.store (c.below [j]) = ownedAt made.store (c.below [j]) := by
  simp only [HostWrote, ↓reduceIte, List.tail_cons] at wrote
  obtain ⟨before, later, _, _, sub, lt, _⟩ := wrote
  have within : (made :: earlier) <:+ (atEnd :: before :: later) := by
    apply List.suffix_of_suffix_length_le row.before sub
    simp only [List.length_cons]
    omega
  have atCall := lands.earlier ex row.before
  have last := lands.earlier ex sub
  have longer : (before :: later).length + 1 < (now :: prior).length := by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega
  obtain ⟨_, _, _, step⟩ := next_machine _ atEnd _ ex (sub.trans (List.suffix_cons _ _)) longer
  have live := Kernel.live_of_step step
  obtain ⟨_, _, initial, here⟩ := origin.running
  have ours := (Others.read_ready atCall.toLandsAt row.ready).symm.trans row.own
  obtain ⟨during, _⟩ := origin.ready atCall.source row.ready ours
  have segment := (until_next_row lands ex during row (fun _ eq => by cases eq)
    (fun _ _ _ eq => by cases eq) _ _ sub within).1
  have total := append_path origin.path segment
  have a := h.from_entry origin.during initial here origin.first origin.chosen fixed origin.path atCall.source (fun _ => row.ready.1) addr
  have z := h.from_entry origin.during initial here origin.first origin.chosen fixed total last.source (fun _ => live) addr
  exact z.2.trans a.2.symm

private theorem now_pairs {s : StrandId} {seen atEnd : Machine SourcePt}
    {fn : HostFn} {args : List Owned} {v : Held} {pairs : List (Place × Held)}
    (ended : hostNowEnd? (made.afterRow s store events) seen s f.origin strand events fn args v pairs = some atEnd) :
    ∃ m : Machine SourcePt, m.store = store ∧ writePairs m s strand.writes pairs = .ok atEnd := by
  have ok : ∀ r : Except String (Machine SourcePt), r.toOption = some atEnd → r = .ok atEnd := by
    rintro (err | m) eq
    · cases eq
    · cases eq
      rfl
  simp only [hostNowEnd?] at ended
  split at ended
  · refine ⟨_, ?_, ok _ ended⟩
    rw [Machine.emit_store, ControlSame.setCounts_store, Machine.afterRow_store]
  · cases ended

/-- The host's writes through the arguments touch no named constant. -/
private theorem pairs_constants {s : StrandId} {holding : List ObjId} {pairs : List (Place × Held)} :
    ∀ {m n : Machine SourcePt}, writePairs m s holding pairs = .ok n →
      ConstantsKept.ConstsSame m.store n.store := by
  induction pairs with
  | nil =>
    intro m n ok
    simp only [writePairs, Except.ok.injEq] at ok
    exact .of_eq (by rw [ok])
  | cons pair rest ih =>
    intro m n ok
    obtain ⟨p, v⟩ := pair
    cases first : lifecycleWrite m s holding p v with
    | error err => simp [writePairs, first] at ok
    | ok next =>
      simp only [writePairs, first] at ok
      exact (ConstantsKept.lifecycleWrite_keeps first).consts.trans (ih ok)

/-- An immediate host call leaves every named constant as its caller had it. -/
theorem immediate_constants {s : StrandId} {act : ActId} {atEnd : Machine SourcePt}
    {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : SourcePt}
    {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier f strand store events (.host fn args false dest writes next))
    (wrote : HostWrote (now :: prior) s made earlier f strand store events
      fn args false dest writes next v values atEnd) :
    ConstantsKept.ConstsSame made.store atEnd.store := by
  simp only [HostWrote, Bool.false_eq_true, ↓reduceIte] at wrote
  obtain ⟨seen, _, ended⟩ := wrote
  obtain ⟨input, eq, pairs⟩ := now_pairs ended
  exact (ConstantsKept.execRow_consts _ _ row.row).trans ((ConstantsKept.ConstsSame.of_eq eq).trans (pairs_constants pairs))

/-- An immediate call performs the row and the host argument writes.
The outcome destination has not been written at this endpoint. -/
theorem support_immediate {base c : Place} {j : Nat} {b : R.BodyTy} {first atEnd : Machine SourcePt}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (origin : ObservationOrigin W first made base) (h : SupportWindow W c j b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (addr : RowEdit.addressTy (R.cells src) first.store
      ((w.realized src env start received).run.rootTy W.below first.store) c = some b)
    {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : SourcePt}
    {v : Held} {values : List Held}
    (row : CallRow R src prior W.call.strand W.call.act made earlier f strand store events
      (.host fn args false dest writes next))
    (wrote : HostWrote (now :: prior) W.call.strand made earlier f strand store events
      fn args false dest writes next v values atEnd) :
    ownedAt atEnd.store (c.below [j]) = ownedAt made.store (c.below [j]) := by
  have atCall := lands.earlier ex row.before
  have ours := (Others.read_ready atCall.toLandsAt row.ready).symm.trans row.own
  obtain ⟨during, point, st, found, stack⟩ := origin.ready atCall.source row.ready ours
  have stEq := Option.some.inj (found.symm.trans row.running)
  subst st
  obtain ⟨live, y, lookup, active, pending, mode, _⟩ := row.ready
  have yEq := Option.some.inj (lookup.symm.trans row.running)
  subst y
  have run : RunningFrame (R.started src start received) env made W.call.strand strand f :=
    ⟨atCall.reaches, live, row.running, pending, mode, _, stack⟩
  have run := (Realized.run_running (R := w.realized src env start received)).mpr run
  have res : (w.realized src env start received).result made strand f =
      .ok store events (.host fn args false dest writes next) := row.row
  obtain ⟨_, _, _, _, _, _, here⟩ := SharesKept.at_of_outside atCall.source run res
  let d := SharesKept.contextOf atCall.source atCall.toLandsAt.run run stack res here
  have control : d.ctl = .host fn args false dest writes next := rfl
  obtain ⟨call⟩ := HostPlaces.host_call d control
  have below := (SharesKept.agrees_top atCall.toLandsAt.run.agree run stack here.point here.body here.state).2
  have ready := HostSites.ready_row stack below call active
  have allowed := host_allowed d W stack (above := []) (g := f) ⟨rfl, ours, point⟩
    during.body during.live.1 control
  obtain ⟨_, _, initial, act⟩ := origin.running
  have before := h.from_entry origin.during initial act origin.first origin.chosen fixed origin.path atCall.source (fun _ => live) addr
  obtain ⟨_, same, window, _⟩ := SupportWindow.row d h during rfl stack before.1
  rw [← HostSites.all_types stack call] at window
  simp only [HostWrote, Bool.false_eq_true, ↓reduceIte] at wrote
  obtain ⟨seen, _, ended⟩ := wrote
  obtain ⟨input, eq, pairs⟩ := now_pairs ended
  have straight := ((reached_strands atCall.source.1 atCall.source.2.2.1).2.2 strand
    (List.mem_of_find?_eq_some row.running)).redirect
  have names : ∀ y ∈ (writes.map strand.reached).zip values, y.1 ∈ dest :: writes := by
    intro y hy
    obtain ⟨q, hq, e⟩ := List.mem_map.mp (List.of_mem_zip hy).1
    rw [Strand.reached_nil straight] at e
    exact List.mem_cons_of_mem _ (e ▸ hq)
  have inputStore : input.store = d.store := eq
  rw [← inputStore] at ready window
  have kept := (h.host ready allowed window names pairs).2
  rw [inputStore] at kept
  exact kept.trans same

end Kernel.ReferentVersions
