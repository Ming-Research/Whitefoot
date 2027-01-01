module

public import Whitefoot.DescribeProof.EdgeArrivals
public import Whitefoot.DescribeProof.EdgeLeaves
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.Others.Begun
public import Whitefoot.DescribeProof.Others.Places

/-!
# What the steps between a strand's rows leave of its arrival (part L8, #2021)

`others_local` proves it at a machine one execution lands at, and
`othersAndAtomic` proves `OthersAndAtomic`. Each root of a strand's state is placed
where the strand reads (`PlacedAt.readable`), so

- a step of another source changes nothing the state reads (`others_since`);
- from the row of an atomic statement to the end of its wait only the statement's
  binding changes (`begun`), which is no root of the state there (`binding_fresh`,
  `waited_since`);
- no root lies in the state of an object the strand does not hold (`RootsSit.apart`);
- a root at a binding of the activation is at that of its own name (`RootsSit.named`, `PlacedAt.bare`).

A member of an overlap site executes no row here: `at_home` in `Others/Home.lean`
says why, and what the members add.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code and the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Others

open CallProof AtomicPoints AtomicWaits RootPlaces StrandLocal

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- From the row of an atomic statement to a machine where the strand waits
there since, its arrival is kept where the roots its state is placed under are
the same and no event since put a reference into one of them. The frame may read
in its caller's activation. -/
theorem waits_kept_at (wf : ∀ p state, R.stateAt src p = some state → state.WellFormed = true)
    (validity : ReadsTrace (R.setting src) (R.history src))
    (ex : Execution (R.started src entryStart received) env (m :: prior)) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (sub : (made :: earlier) <:+ (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready made s f)
    (idle : ∀ n later, (n :: later) <:+ (m :: prior) → earlier.length < later.length → ∀ g, ¬ Ready n s g)
    {Z : Root → Prop} (kept : SameOn Z made.store m.store)
    (placed : ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
      (R.reading src made earlier s f).place x.1 = some p → Z p.root)
    (quiet : ∃ new : List Event, m.trace = made.trace ++ new.toArray ∧
      ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ e ∈ new, ∀ q ts b,
        e.kind = .refBind q ts b → q ≠ .binding f.readAct x.1)
    (inputs : SValuation → Prop) :
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src made earlier s f)
        (R.reading src m prior s f) ∧
      R.ValidFrom src f.readAct (SPt.of f.point) (R.reading src made earlier s f) (R.reading src m prior s f) ∧
      (R.reading src m prior s f).took = (R.reading src made earlier s f).took ∧
      (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src made earlier s f) inputs →
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs) := by
  have left : LeftFrom (m :: prior) s f.readAct made earlier f :=
    ⟨sub, ready, rfl, fun n later within longer g _ => idle n later within longer g⟩
  obtain ⟨r, after, _, first⟩ := Arrivals.record_left ex left
  obtain ⟨settles, took, follows⟩ := arrival_kept (inputs := inputs) (Z := Z) (fun state at_ => wf _ state at_)
    first after kept (constants_kept (newest_reached (execution_suffix _ _ _ ex sub)) (newest_reached ex)) placed
  refine ⟨settles, fun state state_ x mem valid => ?_, took, follows⟩
  obtain ⟨new, trace, apart⟩ := quiet
  have valid : (R.setting src).refValid (R.history src m.trace) (.binding f.readAct x.1) = true := valid
  rw [(validity m.trace (.binding f.readAct x.1)).1] at valid
  show (R.setting src).refValid (R.history src made.trace) (.binding f.readAct x.1) = true
  rw [(validity made.trace (.binding f.readAct x.1)).1]
  have valid : refValid (made.trace ++ new.toArray) (.binding f.readAct x.1) = true := by
    rw [← show m.trace = made.trace ++ new.toArray from trace]
    exact valid
  exact (valid_since new _ (fun e he q ts b bind => apart state state_ x mem e he q ts b bind) valid).1

/-- Root placement at the current point and preservation across an atomic wait. -/
structure WaitingRoots (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) :
    Prop where
  waited : ∀ made earlier, (made :: earlier) <:+ prior → ∀ s f o header seen next st callers, Ready made s f →
    m.strand? s = some st → st.pending = [] → st.mode = .atomic o header seen next → st.frames = f :: callers →
    (∀ n later, (n :: later) <:+ (m :: prior) → earlier.length < later.length → ∀ g, ¬ Ready n s g) →
    ∃ Z : Root → Prop, SameOn Z made.store m.store ∧
      (∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
        (R.reading src made earlier s f).place x.1 = some p → Z p.root) ∧
      ∃ new : List Event, m.trace = made.trace ++ new.toArray ∧
        ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ e ∈ new, ∀ q ts b,
          e.kind = .refBind q ts b → q ≠ .binding f.readAct x.1
  sits : ∀ s f st callers, m.strand? s = some st → st.frames = f :: callers → RootsSit R src m prior s f st.holding
  bare : ∀ s f, Ready m s f → ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
    (R.reading src m prior s f).place x.1 = some p → (∀ y, p.root ≠ .binding f.readAct y) →
      ∀ v, m.store.get? p = some v → v.targets.isNone = true

/-- What `OthersKeep` takes of the execution to `m`, each at the strand it is
used for. `kept` and `waited` name the roots a strand's state is placed under and
say what the steps since left there; `sits` and `bare` say where the roots of
its state at `m` are. None asks that a frame reads in its own activation. -/
structure OthersLocal (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) :
    Prop extends WaitingRoots R src m prior where
  kept : ∀ m0 before, prior = m0 :: before → ∀ s f, Ready m s f → m.strand? s = m0.strand? s →
    ∃ Z : Root → Prop, SameOn Z m0.store m.store ∧ (∀ x, Z (.binding f.readAct x)) ∧
      (∃ new : List Event, m.trace = m0.trace ++ new.toArray ∧ ∀ e ∈ new, Elsewhere f.readAct e) ∧
      ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
        (R.reading src m0 before s f).place x.1 = some p → Z p.root

/-- `OthersKeep` at one machine, from what this execution did up to it. -/
theorem others_at (wf : ∀ p state, R.stateAt src p = some state → state.WellFormed = true)
    (validity : ReadsTrace (R.setting src) (R.history src))
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (here : OthersLocal R src m prior) :
    OthersKeep R src env m prior where
  others := by
    rintro m0 before rfl s f ready same inputs _
    obtain ⟨Z, kept, slots, quiet, placed⟩ := here.kept m0 before rfl s f ready same
    exact others_kept_at wf validity ex ready same kept slots quiet placed inputs
  waits := by
    intro made earlier sub s f o header seen next st callers ready look pending mode frames idle inputs _
    obtain ⟨Z, kept, placed, quiet⟩ := here.waited made earlier sub s f o header seen next st callers ready look pending
      mode frames idle
    exact waits_kept_at wf validity ex (sub.trans (List.suffix_cons _ _)) ready idle kept placed quiet inputs
  apart := fun s f st callers _ look frames none_ _ state_ => (here.sits s f st callers look frames).apart state_ none_
  placed := by
    intro s f ready state state_
    obtain ⟨_, st, found, _, _, _, rest, frames⟩ := id ready
    exact (here.sits s f st rest found frames).named state_ (here.bare s f ready state state_)

/-- The clause `waits` of `OthersKeep`. -/
theorem waited_since {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) (covered : RunsCovered)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (sub : (made :: earlier) <:+ prior) {s : StrandId} {f : Frame SourcePt}
    {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : SourcePt} {st : Strand SourcePt}
    {callers : List (Frame SourcePt)} (ready : Ready made s f) (look : m.strand? s = some st)
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    (idle : ∀ n later, (n :: later) <:+ (m :: prior) → earlier.length < later.length → ∀ g, ¬ Ready n s g) :
    ∃ Z : Root → Prop, SameOn Z made.store m.store ∧
      (∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
        (R.reading src made earlier s f).place x.1 = some p → Z p.root) ∧
      ∃ new : List Event, m.trace = made.trace ++ new.toArray ∧
        ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ e ∈ new, ∀ q ts b,
          e.kind = .refBind q ts b → q ≠ .binding f.readAct x.1 := by
  have ranAt := h.earlier so.execution sub
  have before := soFar_before so sub
  have described : R.Described src env entryStart (made :: earlier) := so.before _ sub
  obtain ⟨_, _, _, g, _, _, _, sub', ready', _, ran, eq, _, _⟩ :=
    FormsProof.waited prior m so.execution st seen look mode
  rw [frames] at eq
  have same : f = g := (List.cons.inj eq).1
  subst g
  have source := SiteCode.has_of_ran h.contexts.sites
    (ready_plain (h.earlier so.execution sub') ready') ran.row
  obtain ⟨strand, fn, s0, st0, inputs0, H⟩ := FormsProof.here_of ranAt covered described ready source
  have staged : AtomicPoints.Staged (R.source src) f.point := by
    obtain ⟨_, y, found, _, _, run, rest, stack⟩ := id ready
    have tops := (keeps covered earlier made ranAt.toLandsAt before y (List.mem_of_find?_eq_some found)).tops
    rw [run, stack, targets_run] at tops
    exact tops.staged _ List.mem_cons_self
  obtain ⟨x, running, holds, stack, _, _, phase, kind, kept, new, trace, binds⟩ :=
    begun h so.execution sub ready look mode frames idle H.fn_ H.caller H.stands
      (fun _ _ _ _ _ _ ran => H.source_of_non_goto ran (by rintro _ eq; cases eq))
      fun r store evs ctl ran o hd n eq =>
        ((ready_turns ranAt covered described ready staged ctl ⟨r, made.store, store, evs, ran⟩).first o hd n eq).imp_right
          fun all => all fn H.fn_
  obtain ⟨q, at_⟩ := placed_at ranAt.toLandsAt covered before running stack
  have readable := at_.readable H.state
  rw [holds] at readable
  have away : ∀ r ∈ st0.roots, ¬ BoundAt f s0 (.binding f.act r.1) := by
    rintro r mem ⟨⟨z, target⟩, targets, root⟩
    have eq := (Root.binding.inj root).2
    have fresh := binding_fresh h.accepts h.reads h.laws H.caller phase H.state H.mem H.named H.stands kind targets
    obtain ⟨v, has⟩ := rooted mem
    have has : st0.rootVer r.1 = some v := has
    rw [eq, fresh] at has
    cases has
  -- No root of the state is at the statement's binding.
  have placed : ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ r ∈ state.roots, ∀ p,
      (R.reading src made earlier s f).place r.1 = some p →
        Readable id s [] p.root ∧ ¬ BoundAt f s0 p.root := by
    intro state state_ r mem p place
    obtain rfl := Option.some.inj (H.state.symm.trans state_)
    refine ⟨readable r mem p place, fun root => ?_⟩
    rcases at_.roots st0 H.state r mem p place with rfl | ⟨_, _, rfl⟩ | ⟨y, points⟩
    · cases constant : constantOfRoot r.1 with
      | none =>
        rw [rootPlace_binding _ constant, at_.own] at root
        exact away r mem root
      | some c =>
        rw [rootPlace_of _ constant] at root
        obtain ⟨_, _, eq⟩ := root
        cases eq
    · obtain ⟨_, _, eq⟩ := root
      cases eq
    · obtain ⟨_, _, eq⟩ := root
      rw [← at_.own] at eq
      exact (at_.given y p points).away _ eq
  refine ⟨fun r => Readable id s [] r ∧ ¬ BoundAt f s0 r, kept, placed,
    new, trace, fun state state_ x mem e he q ts b bind eq => ?_⟩
  obtain rfl := Option.some.inj (H.state.symm.trans state_)
  rw [at_.own] at eq
  have own : f.act.1 = s := by
    rw [← at_.own]
    exact at_.origin
  have written := binds e he q ts b bind f.act own x.1 eq
  rw [eq] at written
  exact away x mem written

/-- **What the steps up to a landed machine leave of the strands they did not
move**, whether or not one of its strands stands before a launch: a run that reads
its references before it launches keeps the record of the names an atomic statement
opened. -/
theorem others_local {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (covered : RunsCovered) (so : DescribedSoFar (R := R) src env entryStart received m prior) :
    OthersLocal R src m prior where
  kept := by
    rintro m0 before rfl s f ready same
    have ran := h.earlier so.execution (List.suffix_refl _)
    obtain ⟨⟨_, step⟩, _⟩ := execution_tail so.execution
    refine (edge_leaves h so.execution).kept (fun s f st ready same found state state_ x mem p place => .inl ?_) ready same
    obtain ⟨_, st', found', _, _, _, rest, frames⟩ := ready_of_same (running_of_stepAt step) ready same
    obtain rfl := Option.some.inj (found.symm.trans found')
    obtain ⟨q, at_⟩ := placed_at ran.toLandsAt covered (soFar_before so (List.suffix_refl _)) found frames
    exact at_.readable state_ x mem p place
  waited := fun _ _ sub _ _ _ _ _ _ _ _ ready look _ mode frames idle =>
    waited_since h covered so sub ready look mode frames idle
  sits := by
    intro s f st callers look frames
    obtain ⟨q, at_⟩ := placed_at h covered so look frames
    have point := (Home.at_home (f := f) h look (by rw [frames]; exact List.mem_cons_self)).2
    refine at_.sits (fun _ st_ => FormsProof.states_referents h.laws (acceptedCodeFormed R src h.accepts h.reads)
      (Formed.accepted_wellFormed R src h.accepts h.reads h.laws) _ _ st_) fun st1 st_ => ?_
    rw [point] at st_
    exact RootPlaces.binding_plain h.static (pt := { f.point with phase := f.point.sourcePhase, caller := none }) rfl st_
  bare := by
    intro s f ready state state_
    obtain ⟨live, st, found, _, owes, run, rest, frames⟩ := id ready
    obtain ⟨q, at_⟩ := placed_at h covered so found frames
    exact at_.bare h.landed.arrived ⟨h.reaches, live, found, owes, run, rest, frames⟩ frames state_

/-- What the steps of other sources and the atomic statements keep, at each machine of
a described execution. -/
theorem keeps_arrivals {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (covered : RunsCovered) (so : DescribedSoFar (R := R) src env entryStart received m prior) :
    OthersKeep R src env m prior :=
  others_at (Formed.accepted_wellFormed R src h.accepts h.reads h.laws) h.validity so.execution
    (others_local h covered so)

end DescribeProof.Others

/-- Between two rows of a strand its arrival is kept, and its state's roots are apart
from the objects it does not hold. -/
theorem othersAndAtomic : OthersAndAtomic :=
  fun covered _ _ _ _ _ _ _ _ premises free _ _ so =>
    have runs := premises.runsAt free (DescribeProof.newest_reached so.execution)
    DescribeProof.Others.keeps_arrivals runs.toLandsAt covered so

end Kernel
