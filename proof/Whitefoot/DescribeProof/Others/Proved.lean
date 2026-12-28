import Whitefoot.DescribeProof.EdgeArrivals
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.Others.Begun
import Whitefoot.DescribeProof.Others.Places

/-!
# What the steps between a strand's rows leave of its arrival (part L8, #2021)

`othersAndAtomic` proves `OthersAndAtomic`. Each root of a strand's state is placed
where the strand reads (`PlacedAt.readable`), so

- a step of another source changes nothing the state reads (`others_kept`);
- from the row of an atomic statement to the end of its wait only the statement's
  binding changes (`begun`), which is no root of the state there (`binding_fresh`,
  `waits_kept`);
- no root lies in the state of an object the strand does not hold (`PlacedAt.apart`);
- a root at a binding of the activation is at that of its own name (`PlacedAt.named`).

A member of an overlap site executes no row here: `at_home` in `Others/Home.lean`
says why, and what the members add.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code and the machine's steps.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Others

open CallProof AtomicPoints AtomicWaits RootPlaces StrandLocal

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The clause `waits` of `OthersKeep`. -/
theorem waits_kept (h : DescribePremises w permits src env entryStart received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (sub : (made :: earlier) <:+ prior) {s : StrandId} {f : Frame SourcePt}
    {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : SourcePt} {st : Strand SourcePt}
    {callers : List (Frame SourcePt)} (ready : Ready made s f) (look : m.strand? s = some st)
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    (idle : ∀ n later, (n :: later) <:+ (m :: prior) → earlier.length < later.length → ∀ g, ¬ Ready n s g)
    (inputs : SValuation → Prop) :
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src made earlier s f)
        (R.reading src m prior s f) ∧
      R.ValidFrom src f.readAct (SPt.of f.point) (R.reading src made earlier s f) (R.reading src m prior s f) ∧
      (R.reading src m prior s f).took = (R.reading src made earlier s f).took ∧
      (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src made earlier s f) inputs →
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs) := by
  have before := soFar_before so sub
  have described : R.Described src env entryStart (made :: earlier) := so.before _ sub
  obtain ⟨_, _, _, g, _, _, _, sub', ready', _, ran, eq, _, _⟩ :=
    FormsProof.waited prior m so.execution st seen look mode
  rw [frames] at eq
  have same : f = g := (List.cons.inj eq).1
  subst g
  have source := SiteCode.has_of_ran h.contexts.sites
    (Home.ready_home h free (newest_reached (soFar_before so sub').execution) ready').2 ran.row
  obtain ⟨strand, fn, s0, st0, inputs0, H⟩ := FormsProof.here_of h covered free before described ready source
  have reach0 := newest_reached before.execution
  obtain ⟨owned, _⟩ := owned_reached h free reach0
  have staged : AtomicPoints.Staged (R.source src) f.point := by
    obtain ⟨_, y, found, _, _, run, rest, stack⟩ := id ready
    have tops := (keeps h covered free earlier made before y (List.mem_of_find?_eq_some found)).tops
    rw [run, stack, targets_run] at tops
    exact tops.staged _ List.mem_cons_self
  obtain ⟨x, z, target, running, holds, stack, _, _, phase, kind, targets, kept, new, trace, binds⟩ :=
    begun h free so.execution sub ready look mode frames idle H.fn_ H.caller H.stands
      (fun r _ _ _ _ _ ran => by
        rcases H.shape h free before with sourceRow | ⟨_, prep⟩ | ⟨_, header⟩
        · exact sourceRow
        · obtain ⟨_, eq⟩ := (prep _ _).1 _ _ _ ran
          cases eq
        · rw [header] at ran
          obtain ⟨_, eq⟩ := own_execRow_finishes r
            (loopHeaderRow_finishes (Q := fun c => ∃ q, c = .goto q) (fun q => ⟨q, rfl⟩) _ _ _) ran
          cases eq)
      fun r store evs ctl ran o hd n eq =>
        ((ready_turns h covered free before described ready staged ctl ⟨r, made.store, store, evs, ran⟩).first o hd n eq).imp_right
          fun all => all fn H.fn_
  obtain ⟨q, at_⟩ := placed_at h covered free before running stack
  have readable := at_.readable H.state
  rw [holds] at readable
  have fresh := binding_fresh h.accepts h.reads h.laws H.caller phase H.state H.mem H.named H.stands kind targets
  have away : ∀ r ∈ st0.roots, r.1 ≠ binderName z (f.point.pos ++ [0]) := by
    intro r mem eq
    obtain ⟨v, has⟩ := rooted mem
    have has : st0.rootVer r.1 = some v := has
    rw [eq, fresh] at has
    cases has
  -- No root of the state is at the statement's binding.
  have placed : ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ r ∈ state.roots, ∀ p,
      (R.reading src made earlier s f).place r.1 = some p →
        Readable s [] p.root ∧ p.root ≠ .binding f.act (binderName z (f.point.pos ++ [0])) := by
    intro state state_ r mem p place
    obtain rfl := Option.some.inj (H.state.symm.trans state_)
    refine ⟨readable r mem p place, fun root => ?_⟩
    rcases at_.roots st0 H.state r mem p place with rfl | ⟨_, _, rfl⟩ | ⟨y, points⟩
    · exact away r mem (Root.binding.inj root).2
    · cases root
    · rw [← at_.own] at root
      exact (at_.given y p points).1.away _ root
  have left : LeftFrom (m :: prior) s f.readAct made earlier f :=
    ⟨sub.trans (List.suffix_cons _ _), ready, rfl, fun n later within longer g _ => idle n later within longer g⟩
  obtain ⟨r, after, _, first⟩ := Arrivals.record_left so.execution left
  obtain ⟨settles, took, follows⟩ := arrival_kept (inputs := inputs)
    (Z := fun r => Readable s [] r ∧ r ≠ .binding f.act (binderName z (f.point.pos ++ [0])))
    (fun state state_ => Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ state state_) first after kept
    (constants_kept reach0 (newest_reached so.execution)) placed
  refine ⟨settles, fun state state_ r mem valid => ?_, took, follows⟩
  obtain rfl := Option.some.inj (H.state.symm.trans state_)
  rw [at_.own] at valid ⊢
  have valid : (R.setting src).refValid (R.history src m.trace) (.binding f.act r.1) = true := valid
  rw [(h.validity m.trace (.binding f.act r.1)).1] at valid
  show (R.setting src).refValid (R.history src made.trace) (.binding f.act r.1) = true
  rw [(h.validity made.trace (.binding f.act r.1)).1]
  have valid : refValid (made.trace ++ new.toArray) (.binding f.act r.1) = true := by
    rw [← show m.trace = made.trace ++ new.toArray from trace]
    exact valid
  refine (valid_since new _ (fun e he q ts b bind eq => ?_) valid).1
  have own : f.act.1 = s := by
    rw [← at_.own]
    exact at_.origin
  have written := binds e he q ts b bind f.act own r.1 eq
  rw [eq] at written
  exact away r mem (Root.binding.inj written).2

/-- What the steps of other sources and the atomic statements keep, at each machine of
a described execution. -/
theorem keeps_arrivals (h : DescribePremises w permits src env entryStart received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) : OthersKeep R src env m prior where
  others := by
    rintro m0 before rfl s f ready same inputs _
    obtain ⟨_, st, found, _, _, _, rest, frames⟩ := id ready
    have found0 : m0.strand? s = some st := same.symm.trans found
    obtain ⟨q, at_⟩ := placed_at h covered free (soFar_before so (List.suffix_refl _)) found0 frames
    exact others_kept h free so.execution ready same found0 (fun state state_ => at_.readable state_) inputs
  waits := fun _ _ sub _ _ _ _ _ _ _ _ ready look _ mode frames idle inputs _ =>
    waits_kept h covered free so sub ready look mode frames idle inputs
  apart := by
    intro s f st callers o look frames none_ state state_
    obtain ⟨q, at_⟩ := placed_at h covered free so look frames
    have point := (Home.at_home (f := f) h free (newest_reached so.execution) look (by rw [frames]; exact List.mem_cons_self)).2
    have plain := state_
    rw [point] at plain
    exact at_.apart state_ (FormsProof.states_referents h.laws (acceptedCodeFormed R src h.accepts h.reads)
      (Formed.accepted_wellFormed R src h.accepts h.reads h.laws) _ _ state_) (RootPlaces.binding_plain h
        (pt := { f.point with caller := none }) rfl plain) none_
  placed := by
    intro s f ready state state_
    obtain ⟨live, st, found, _, owes, run, rest, frames⟩ := id ready
    obtain ⟨q, at_⟩ := placed_at h covered free so found frames
    have reach := newest_reached so.execution
    exact at_.named (owned_reached h free reach).1 ⟨reach, live, found, owes, run, rest, frames⟩ frames state_

end DescribeProof.Others

/-- Between two rows of a strand its arrival is kept, and its state's roots are apart
from the objects it does not hold. -/
theorem othersAndAtomic : OthersAndAtomic :=
  fun covered _ _ _ _ _ _ _ _ premises free _ _ so => DescribeProof.Others.keeps_arrivals premises covered free so

end Kernel
