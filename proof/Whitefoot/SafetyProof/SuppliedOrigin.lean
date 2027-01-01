module

public import Whitefoot.SafetyProof.SupplySite
public import Whitefoot.SafetyProof.EntryTransfer
public import Whitefoot.CallProof.RowNodes
public import Whitefoot.DescribeProof.OrdinaryFrames
public import Whitefoot.DescribeProof.SuppliedEntry
public import Whitefoot.SafetyPremises.Calls

/-! The origin of a supplied activation, before any entry-value proof.
None of the lemmas assumes that launches are absent. -/

@[expose] public section

namespace Kernel.SuppliedOrigin

open CallProof

theorem basis {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {permits : HostPermits}
    (accepts : R.Accepts src) (calls : CallPremises w src env start received)
    (base : R.TrustedBase permits src env start)
    (free : RaceFreeRuns (R.started src start received) env) :
    letI := R.bodyTypes src
    Laid (R.functions src) (R.started src start received) (w.realization src) :=
  letI := R.bodyTypes src
  ⟨accepts.calls, (calls.realizes free).1, calls.structural, calls.members, base.supplied⟩

/-- Identify the definition even when the strand is waiting at a guard. -/
theorem marker {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt}
    {p : Nat} {y : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo (R.started src start received) env ms p)
    (laid : letI := R.bodyTypes src; Laid (R.functions src) (R.started src start received) (w.realization src))
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (placed : PointsPlaced w src) (hy : y ∈ (ms p).strands) (hf : f ∈ y.frames)
    (outside : ¬ R.InSource src f.point) : ∃ fn, (R.layout src).supplied f.point = some fn := by
  letI := R.bodyTypes src
  obtain ⟨fn, point, _⟩ := (laid.frames_known paths.selfTail run p (Nat.le_refl _) y hy).1 f hf
  cases point with
  | node _ _ site _ =>
    have site : (R.layout src).site f.point = some (fn, _) := site
    exact absurd (placed.source _ (.inl (by rw [site]; rfl))) outside
  | ended last =>
    have last : w.memberEnd f.point = some fn := last
    exact absurd (placed.source _ (.inr (by rw [last]; rfl))) outside
  | supplied _ _ _ marked => exact ⟨fn, marked⟩

/-- Use the present frame itself as the occurrence required by SuppliedRun. -/
theorem current {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt}
    {p : Nat} {y : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo (R.started src start received) env ms p)
    (laid : letI := R.bodyTypes src; Laid (R.functions src) (R.started src start received) (w.realization src))
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (placed : PointsPlaced w src) (hy : y ∈ (ms p).strands) (hf : f ∈ y.frames)
    (outside : ¬ R.InSource src f.point) : SuppliedRun (w.realization src) ms p f.act := by
  exact ⟨p, Nat.le_refl _, y, hy, f, hf, rfl, marker run laid paths placed hy hf outside⟩

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
  {prog : Prog T K} {c : C} {r : Realization T P} {env : Env}
  {ms : Nat → Machine P} {p : Nat} {act : ActId}

/-- Locate the issuing turn, its caller and its callee on this history.
The call node alone does not give the machine's control or the arguments. -/
theorem origin (run : RunTo c env ms p) (laid : Laid prog c r)
    (paths : PathsResolveByStep prog r) (seen : SuppliedRun r ms p act) :
    ∃ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (gn : String)
      (k : Nat) (gf : Fn T K) (gb : BodyView T) (site : CallSite) (fd : Fn T K),
      j < p ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) act ∧
      AtNode prog r g.point gn k gf gb ∧ k ∈ reachableVertices gb ∧
      (gb.node k).callSite? = some site ∧ prog.fn? site.callee = some fd ∧ fd.body = none ∧
      ∀ i y z h, i < p → BeginsAt c env (ms i) y z h (ms (i + 1)) act →
        j = i ∧ s = y ∧ g = h := by
  obtain ⟨t, le, fn, fd, began, lookup, body⟩ := supplied_of run laid paths seen
  rcases began.how with first | ⟨j, s, st, g, gn, k, gf, gb, site, edge, node, reach, call, lt, eq⟩ |
      ⟨_, _, _, _, _, _, _, edge, node, _, absent, lt⟩
  · obtain ⟨_, _, _, start⟩ := began.entry run first le
    obtain rfl := Option.some.inj (lookup.symm.trans start.fn)
    exact absurd (start.body.symm.trans body) (Option.some_ne_none _)
  · have before := Nat.lt_of_lt_of_le lt le
    rw [eq] at lookup
    exact ⟨j, s, st, g, gn, k, gf, gb, site, fd, before, edge, node, reach, call, lookup, body,
      fun _ _ _ _ earlier other => begins_once run edge before other earlier⟩
  · obtain ⟨_, call⟩ := supplied_call run laid paths edge (Nat.lt_of_lt_of_le lt le) seen node
    exact absurd (call.symm.trans absent) (Option.some_ne_none _)

/-- A self-tail transfer would name the caller, which has a body.
When the endpoint is the new frame's first attempt, use that frame directly. -/
theorem first (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r)
    {y : StrandId} {z : Strand P} {f : Frame P} (now : RunningFrame c env (ms p) y z f)
    (seen : SuppliedRun r ms p f.act) :
    ∃ j s st g ctl, j < p ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) f.act ∧
      RowAt c env (ms j) s st g ctl ∧
      (∀ entry args rel, ctl ≠ .tail entry args rel) ∧
      (∀ members cells next, ctl ≠ .overlap members cells next) ∧
      FirstRuns c env ms j f.act (j + 1) := by
  obtain ⟨j, s, st, g, gn, k, gf, gb, site, fd, lt, edge, node, reach, call, lookup, body, _⟩ :=
    origin run laid paths seen
  have stays : ∀ target facts, gb.node k ≠ .tail target facts := by
    intro target facts tail
    have direct : facts.directSelf = true := by
      have ok := (laid.node node.fn node.body reach).2
      rw [tail] at ok
      cases d : facts.directSelf with
      | true => rfl
      | false =>
        exfalso
        simp [nodeCheck, fn10Check, d] at ok
    rw [tail] at call
    change some target = some site at call
    obtain rfl : target = site := Option.some.inj call
    rw [paths.selfTail gn gf gb k _ facts node.fn node.body tail direct] at lookup
    obtain rfl := Option.some.inj (lookup.symm.trans node.fn)
    exact absurd (node.body.symm.trans body) (Option.some_ne_none _)
  obtain ⟨_, _, look, owes, mode, _, frames⟩ := edge.running
  obtain ⟨store, evs, ctl, _, _, ran, _⟩ := ReplaySteps.rowNext edge.step look owes mode frames
  have row : RowAt c env (ms j) s st g ctl := ⟨edge.running, store, evs, ran⟩
  obtain ⟨noTail, noSite⟩ := CallProof.call_control laid row node reach call stays
  refine ⟨j, s, st, g, ctl, lt, edge, row, noTail, noSite, ?_⟩
  rcases Nat.lt_or_eq_of_le (show j + 1 ≤ p from lt) with later | last
  · exact first_run run later edge row noTail noSite
  · rw [last]
    exact ⟨lt, ⟨y, z, f, now, rfl⟩, fun _ _ _ _ _ _ => by omega⟩

/-- Recover the actual call or start, its store after binding the arguments
and the validity of the installed references. Only the issuing strand's
control is constrained. Reference validity requires recording. The new frame need not have taken a step. -/
theorem installed {m n : Machine P} {s t : StrandId} {x y : Strand P}
    {g f : Frame P} {ctl : Control P}
    (edge : BeginsAt c env m s x g n act) (row : RowAt c env m s x g ctl)
    (site : ∀ members cells next, ctl ≠ .overlap members cells next)
    (now : RunningFrame c env n t y f) (same : f.act = act) :
    DescribeProof.Began c m n t f ∧ Ready n t f ∧
      ∃ a ∈ stepArrivals m n, a.strand = t ∧ a.frame = f := by
  have unique : ∀ {z h fs u es other}, DescribeProof.RanRow c m s z h fs u es other → ctl = other := by
    intro z h fs u es other ran
    obtain ⟨⟨_, _, look, _, _, callers, frames⟩, _, _, ran'⟩ := row
    obtain rfl := Option.some.inj (look.symm.trans ran.found)
    obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans ran.frames)
    have eq := ran'.symm.trans ran.ran
    cases eq
    rfl
  obtain ⟨_, live, found, idle, mode, rest, frames⟩ := now
  have from_ := DescribeProof.own_frames_at
    (fun ran => site _ _ _ (unique ran))
    edge.step y (List.mem_of_find?_eq_some found)
  rcases from_ with ⟨old, mem, ⟨_, kept⟩, _⟩ | ⟨h, below, top, active, _, ⟨_, began⟩ | replaced, _⟩
  · have head_ : f ∈ y.frames := by rw [frames]; exact List.mem_cons_self
    obtain ⟨k, hk, eq⟩ := kept f head_
    exact (edge.fresh old mem k hk (eq.trans same)).elim
  · obtain ⟨eq, _⟩ := List.cons.inj (frames.symm.trans top)
    subst h
    rw [ReplaySteps.foundId found] at began
    have ready : Ready n t f := ⟨live, y, found, active, idle, mode, rest, frames⟩
    refine ⟨began, ready, ReadyArrivalsProof.stepArrives (src := .strand s) edge.running.1 edge.step ready ?_⟩
    intro unchanged
    have old : y ∈ m.strands := List.mem_of_find?_eq_some (unchanged.symm.trans found)
    exact edge.fresh y old f (by rw [frames]; exact List.mem_cons_self) same
  · exact absurd idle replaced.pending

/-- An entry established at the issuing turn suffices at a later attempt.
The original run supplies the suffix, and the activation identifies the
definition even if other strands have called the same instance. -/
theorem through {R : Reader} {w : Witness R} {src : SourceProgram}
    {start : EntryStart} {received : start.Formed} {permits : HostPermits}
    {history : Nat → Machine SourcePt} {j : Nat} {s₀ s : StrandId}
    {st₀ st : Strand SourcePt} {f₀ f : Frame SourcePt}
    {fn : String} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty}
    (run : RunTo (R.started src start received) env history p)
    (base : R.TrustedBase permits src env start)
    (laid : letI := R.bodyTypes src; Laid (R.functions src) (R.started src start received) (w.realization src))
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (placed : PointsPlaced w src) (lt : j < p)
    (began : RunningFrame (R.started src start received) env (history (j + 1)) s₀ st₀ f₀)
    (now : RunningFrame (R.started src start received) env (history p) s st f)
    (same : f₀.act = f.act) (outside : ¬ R.InSource src f.point)
    (entry : (R.layout src).entry fn = some f₀.point)
    (marked : (R.layout src).supplied f₀.point = some fn)
    (declared : R.declaration src fn = some (sig, ty, written))
    (meets : EntryMeets (R.setting src) sig
      (arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f₀ (history (j + 1)))) :
    ∀ why, stepStrand (R.started src start received) env (history p) s ≠ .stop (.stuck why) := by
  letI := R.bodyTypes src
  obtain ⟨_, frames⟩ := now.2.2.2.2.2
  obtain ⟨_, frames₀⟩ := began.2.2.2.2.2
  have top : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have top₀ : f₀ ∈ st₀.frames := by rw [frames₀]; exact List.mem_cons_self
  obtain ⟨name, point, kept⟩ := laid.one_function paths run (Nat.le_refl _)
    (List.mem_of_find?_eq_some now.2.2.1) top
  have here : (R.layout src).supplied f.point = some fn := by
    cases point with
    | node _ _ site _ =>
      have site : (R.layout src).site f.point = some (name, _) := site
      exact absurd (placed.source _ (.inl (by rw [site]; rfl))) outside
    | ended last =>
      have last : w.memberEnd f.point = some name := last
      exact absurd (placed.source _ (.inr (by rw [last]; rfl))) outside
    | supplied lookup body _ tag =>
      have earlier := (kept ⟨_, lookup, body⟩).2 (j + 1) lt st₀
        (List.mem_of_find?_eq_some began.2.2.1) f₀ top₀ same
      cases earlier with
      | node lookup' body' _ _ =>
        obtain rfl := Option.some.inj (lookup.symm.trans lookup')
        rw [body] at body'
        cases body'
      | ended last =>
        rw [(laid.members.2.2.1 fn _ entry).2] at last
        cases last
      | supplied _ _ _ tag₀ =>
        have eq : name = fn := Option.some.inj (tag₀.symm.trans marked)
        exact tag.trans (congrArg some eq)
  intro why
  rw [stepStrand_started]
  have first : RunningFrom (R.code src) env (R.startOf src start) (history (j + 1)) s₀ st₀ f₀ :=
    ⟨reaches_started.1 began.1, began.2⟩
  have path := reaches_started.1 (run.reaches (i := j + 1) (j := p) lt (Nat.le_refl _))
  have last : RunningFrom (R.code src) env (R.startOf src start) (history p) s st f :=
    ⟨reaches_started.1 now.1, now.2⟩
  exact (base.definitions (history (j + 1)) (history p) s₀ s st₀ st f₀ f fn sig ty written
    first entry marked
    path last ((Invocation.of_paths (c := R.started src start received) first path last).mpr same.symm) here declared meets).1 why

/-- The declaration and binding names belong to the issue whose
arguments and call information the local transfer uses. -/
theorem Issue.meets {R : Reader} {src : SourceProgram} {point : SourcePt} {a : ActId}
    {reach : StrandReach} {store : Store} {ctl : Control SourcePt}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {sig : EntrySig (R.setting src)}
    (i : Issue R src point a reach store ctl f.point)
    (bound : DescribeProof.EntryRows.Bound m i.out f.act i.args)
    (signed : DescribeProof.EntryRows.Signed R src f.point i.info sig)
    (t : EntryTransfer (R.setting src) (R.history src) m s f sig)
    (info : t.info = i.info) (args : t.args = i.args) (out : t.store = i.out) :
    EntryMeets (R.setting src) sig (arrivalRead (R.setting src) (R.history src) referentBinding none s f m) :=
  t.meets (by rw [args, out]; exact bound) (by rw [info]; exact signed.entered) signed.plain

/-- The evidence still needed at the issuing row: the arguments' evaluation
in the caller's local state, and, for the parameters that evaluation gives,
the observations of `EntryTransfer`. The row itself supplies the binding of
the arguments, the freshness of their activation and their validity. -/
def Installs (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (history : Nat → Machine SourcePt) (p : Nat) (act : ActId) : Prop :=
  ∀ j y z g ctl s₀ st₀ f₀, j < p →
      BeginsAt (R.started src start received) env (history j) y z g (history (j + 1)) act →
      RowAt (R.started src start received) env (history j) y z g ctl →
      (∀ entry args rel, ctl ≠ .tail entry args rel) →
      (∀ members cells next, ctl ≠ .overlap members cells next) →
      RunningFrame (R.started src start received) env (history (j + 1)) s₀ st₀ f₀ →
      f₀.act = act →
      (DescribeProof.Began (R.started src start received) (history j) (history (j + 1)) s₀ f₀ ∧
        Ready (history (j + 1)) s₀ f₀ ∧
        ∃ a ∈ stepArrivals (history j) (history (j + 1)), a.strand = s₀ ∧ a.frame = f₀) →
      DeclarationsAgree R src ∧
      ∃ i : Issue R src g.point g.act z.reach (history j).store ctl f₀.point,
        ∀ sig, DescribeProof.EntryRows.Signed R src f₀.point i.info sig →
          ∃ st, ∃ a caller : ArrivalAt (R.setting src), ∃ inputs values v, a.store = (history j).store ∧
            ArgumentsGiven R src (history j) y g st i.before i.info a inputs i.out i.events ctl caller values ∧
            values v ∧ CoversUnder (R.setting src) (st.applyAll i.before) caller v ∧
            ∀ params, ReturnArgs (R.setting src) (st.applyAll i.before) i.info v params →
              (∀ e ∈ params, (e.name, e.held) ∈ i.args) →
              ∃ t : EntryTransfer (R.setting src) (R.history src) (history (j + 1)) s₀ f₀ sig,
                t.info = i.info ∧ t.args = i.args ∧ t.store = i.out ∧ t.params = params ∧
                t.st = st.applyAll i.before ∧ t.caller = caller ∧ t.v = v

/-- Reduce a non-source attempt to entry evidence on its own issuing
edge. The callback sees the actual control even for an immediate attempt.
It supplies the local judgment and actual arguments, without progress of the supplied frame. -/
theorem excluded {R : Reader} {w : Witness R} {src : SourceProgram}
    {start : EntryStart} {received : start.Formed} {permits : HostPermits}
    {history : Nat → Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo (R.started src start received) env history p)
    (accepts : R.Accepts src) (calls : CallPremises w src env start received)
    (base : R.TrustedBase permits src env start)
    (free : RaceFreeRuns (R.started src start received) env)
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (placed : PointsPlaced w src)
    (now : RunningFrame (R.started src start received) env (history p) s st f)
    (outside : ¬ R.InSource src f.point)
    (install : Installs R src env start received history p f.act) :
    ∀ why, stepStrand (R.started src start received) env (history p) s ≠ .stop (.stuck why) := by
  letI := R.bodyTypes src
  have laid := basis accepts calls base free
  obtain ⟨_, frames⟩ := now.2.2.2.2.2
  have top : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have seen := current (w := w) run laid paths placed (List.mem_of_find?_eq_some now.2.2.1) top outside
  obtain ⟨j, y, z, g, ctl, lt, edge, row, tail, site, initial⟩ := first run laid paths now seen
  obtain ⟨s₀, st₀, f₀, began, same⟩ := initial.runs
  obtain ⟨decls, i, transfer⟩ :=
    install j y z g ctl s₀ st₀ f₀ lt edge row tail site began same
      (installed edge row site began same)
  obtain ⟨sig, _, _, declared, entry, marked, signed⟩ :=
    DescribeProof.EntryRows.supplied_signed decls i.given i.site.lookup i.site.kind i.site.named
  obtain ⟨state, a, caller, inputs, values, v, _, taken, hv, cov, observed⟩ := transfer sig signed
  obtain ⟨params, given, passed⟩ := givenParams i.enters taken hv cov
  obtain ⟨t, info, args, out, _⟩ := observed params given passed
  obtain ⟨rest, frames₀⟩ := began.2.2.2.2.2
  have bound := i.bound edge (List.mem_of_find?_eq_some began.2.2.1)
    (by rw [frames₀]; exact List.mem_cons_self) same decls
  exact through (w := w) (j := j) run base laid paths placed lt began now same outside
    entry marked declared (i.meets bound signed t info args out)

/-- An operation failure must be in the source once the linked entry
and guard obligations are supplied. Neither case needs a sequential
execution, and the guard case does not assume a running row. -/
theorem sourceOnly {R : Reader} {w : Witness R} {src : SourceProgram}
    {start : EntryStart} {received : start.Formed} {permits : HostPermits}
    {history : Nat → Machine SourcePt} {s : StrandId} {why : String}
    (run : RunTo (R.started src start received) env history p)
    (accepts : R.Accepts src) (calls : CallPremises w src env start received)
    (base : R.TrustedBase permits src env start)
    (free : RaceFreeRuns (R.started src start received) env)
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (placed : PointsPlaced w src) (guards : SuppliedGuardsDefined R src env start)
    (install : ∀ st f, RunningFrame (R.started src start received) env (history p) s st f →
      ¬ R.InSource src f.point → Installs R src env start received history p f.act)
    (stop : stepStrand (R.started src start received) env (history p) s = .stop (.stuck why))
    (owner : stuckOwner why = some .operations) : RunsSource (R := R) src (history p) s := by
  intro st f rest found frames
  apply Classical.byContradiction
  intro outside
  have reach := run.started (Nat.le_refl p)
  rcases StepReasons.stop_operations stop owner with
    ⟨_, _, ready, _, _⟩ | ⟨t, o, hd, seen, next, look, _, _, mode, _, _, test⟩
  · obtain ⟨live, t, look, _, idle, mode, _⟩ := ready
    have same := Option.some.inj (look.symm.trans found)
    subst t
    have now : RunningFrame (R.started src start received) env (history p) s st f :=
      ⟨reach, live, found, idle, mode, rest, frames⟩
    exact excluded run accepts calls base free paths placed now outside
      (install st f now outside) why stop
  · have same := Option.some.inj (look.symm.trans found)
    subst t
    have top : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
    obtain ⟨fn, marked⟩ := marker run (basis accepts calls base free) paths placed
      (List.mem_of_find?_eq_some found) top outside
    exact guards _ s st f rest fn o hd seen next (reaches_started.1 reach)
      found frames marked mode why test owner

#print axioms sourceOnly
#print axioms excluded
#print axioms through
#print axioms basis
#print axioms current
#print axioms origin
#print axioms first

end Kernel.SuppliedOrigin
