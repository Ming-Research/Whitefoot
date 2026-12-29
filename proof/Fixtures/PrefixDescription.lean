import Whitefoot.OwnProofs.MemberLaunch
import Whitefoot.ConcurrencyProof.MemberLineage.Advance
import Whitefoot.DescribeProof.MemberFrames
import Whitefoot.SourceCopies
import Whitefoot.ConcurrencyProof.PlainPoints
import Fixtures.ReaderConditions
import Whitefoot.SourceSitesFormed
import Whitefoot.DescribeProof.PassedRows
import Whitefoot.DescribeProof.Prefix
import Whitefoot.SafetyProof.PrefixInduction

/-!
# One execution prefix, applied

The first part applies the results of `DescribeProof/Prefix.lean` and
`ObjectPrefix.lean` at each way a strand arrives, from hypotheses that name the
one execution. The second part constructs, on executed prefixes of the first
overlap case, what those results take of a site: the step that launches its
members, a member that calls in order, a member's return to the next member and
to the starter, and the first step that takes the site's permission. A variant whose
two calls name references declared before them has the step that reads those
references first.

The case runs with `listedParams`: a callee that resolves to nothing gives a
listed reason, and no call of the case is one.
-/

namespace PrefixDescription

open Kernel Kernel.DescribeProof Kernel.ReadyArrivalsProof

/-! ## Arrivals -/

section Arrivals

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m n : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}

/-- The entry has no predecessor, so nothing is asked of one. -/
example (facts : ProgramFacts R src) (ex : Execution (R.started src start received) env [m]) (order : NoneTaken m)
    (members : ∀ n ∈ [m], n.CallsOrLaunch (R.code src)) (here : LocalAt R src env start received m []) : R.DescribedBefore src env start [m] := by
  have so : DescribedSoFar (R := R) src env start received m [] := ⟨ex, order, members, fun ms sub => by
    rw [List.suffix_nil.mp sub]
    exact True.intro⟩
  exact prefix_description facts so (fun _ _ sub => absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)) here

/-- One step later the entry's own calls are used, and not the new machine's. -/
example (facts : ProgramFacts R src) (ex : Execution (R.started src start received) env [n, m]) (order : NoneTaken n)
    (members : ∀ k ∈ [n, m], k.CallsOrLaunch (R.code src))
    (first : LocalAt R src env start received m []) (calls : CallsTake R src env start m [])
    (here : LocalAt R src env start received n [m]) : R.DescribedBefore src env start [n, m] := by
  have so : DescribedSoFar (R := R) src env start received m [] :=
    ⟨(execution_tail ex).2, noneTaken_before ex order, fun k hk => members k (List.mem_cons_of_mem _ hk),
      fun ms sub => by
      rw [List.suffix_nil.mp sub]
      exact True.intro⟩
  have before := prefix_description facts so
    (fun _ _ sub => absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)) first
  refine prefix_description facts ⟨ex, order, members, before⟩ (fun k later sub => ?_) here
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact calls
  · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)

/-- A machine whose next step takes a permission is described from the steps
before it. The step is no input. -/
example {later : Machine SourcePt} {from_ : StepSource} (facts : ProgramFacts R src)
    (ex : Execution (R.started src start received) env (m :: prior)) (order : NoneTaken m)
    (members : ∀ n ∈ m :: prior, n.CallsOrLaunch (R.code src))
    (_step : stepAt (R.started src start received) env m from_ = some later) (_taken : ¬ NoneTaken later)
    (past : ∀ u v from_, Reaches (R.started src start received) env (Machine.start (R.started src start received)) u →
      stepAt (R.started src start received) env u from_ = some v →
      Reaches (R.started src start received) env v m → ∀ ys, Execution (R.started src start received) env (u :: ys) →
        R.Described src env start (u :: ys) ∧ CallsTake R src env start u ys)
    (here : DescribedSoFar (R := R) src env start received m prior → LocalAt R src env start received m prior) :
    R.Described src env start (m :: prior) :=
  description_step facts ex order members past here _ (List.suffix_refl _)

/-- `description_step` is the step of #2237's induction over execution prefixes:
its hypothesis is `Before` of the histories of each strict predecessor. A machine's
calls are supplied once it is described. -/
example (facts : ProgramFacts R src)
    (inputs : ∀ m prior, DescribedSoFar (R := R) src env start received m prior → LocalAt R src env start received m prior)
    (outgoing : ∀ m prior, DescribedSoFar (R := R) src env start received m prior →
      R.DescribedBefore src env start (m :: prior) → CallsTake R src env start m prior)
    (ex : Execution (R.started src start received) env (m :: prior)) (order : NoneTaken m)
    (members : ∀ k, Reaches (R.started src start received) env (Machine.start (R.started src start received)) k →
      NoneTaken k → k.CallsOrLaunch (R.code src)) :
    R.Described src env start (m :: prior) :=
  (Kernel.PrefixInduction.prefixes
    (fun m prior => R.Described src env start (m :: prior) ∧ CallsTake R src env start m prior)
    (fun m prior ex order past => by
      have calls : ∀ k ∈ m :: prior, k.CallsOrLaunch (R.code src) := fun k hk =>
        have ⟨front, back, eq⟩ := List.append_of_mem hk
        have reach := ClauseReads.reaches_of_mem ex hk
        members k reach fun x hx => order x (members_of_reaches reach (reaches_newest ex ⟨front, eq.symm⟩) hx)
      have all := description_step facts ex order calls past (inputs m prior)
      exact ⟨all _ (List.suffix_refl _), outgoing m prior (prefix_inputs ex order calls past).1 all⟩) ex order).1

variable (facts : ProgramFacts R src) (so : DescribedSoFar (R := R) src env start received m prior)
  (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
  (here : LocalAt R src env start received m prior)

include facts so here

/-- A strand a step left alone. -/
example {m0 : Machine SourcePt} {before : List (Machine SourcePt)} (eq : prior = m0 :: before) (ready : Ready m s f)
    (same : m.strand? s = m0.strand? s) (inputs : SValuation → Prop)
    (traced : R.Traced src s f.readAct (m0 :: before) (SPt.of f.point) (R.reading src m0 before s f) inputs) :
    (R.reading src m prior s f).took = (R.reading src m0 before s f).took :=
  ((others_field facts so here).others m0 before eq s f ready same inputs traced).2.2.1

/-- A member of a site run in order, at its entry and past its return. -/
example (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {p : SourcePt}
    (last : R.lastPoint src prior s f = some p) (member : p.returnsMember = true) :
    (Reader.Launches (m :: prior) s f → ∃ m0 before f0, prior = m0 :: before ∧ Ready m0 s f0 ∧
      f0.readAct = f.readAct) ∧ R.ReachedFrom src m prior s f (SPt.of p) := by
  have steps := sites_field facts so here
  refine ⟨fun launch => ?_, steps.returns s f ready arrives p last member⟩
  obtain ⟨m0, before, f0, eq, ready0, act, _⟩ := steps.launches s f ready launch
  exact ⟨m0, before, f0, eq, ready0, act⟩

include calls

/-- A callee's first row. -/
example (ready : Ready m s f) (source : R.InSource src f.point) (arrives : Reader.Arrives (m :: prior) s f)
    (first : R.lastPoint src prior s f = none) :
    ∃ q sig, SymCode.into (R.symbolic src) q = .entry sig ∧ R.ReachedFrom src m prior s f q :=
  (enters_field facts so calls here).enters s f ready source arrives first

/-- A caller resumed past its call. -/
example (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {p : SourcePt}
    (last : R.lastPoint src prior s f = some p) (passes : PassesCall (R.symbolic src) (SPt.of p)) :
    ∃ q before info after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after ∧
      R.ReachedFrom src m prior s f q :=
  (enters_field facts so calls here).returns s f ready arrives p last passes

/-- **The local facts come from the executed prefix.** `LandsAt` speaks of the
rows already executed and of the last edge; the rows of `m` are asked for their
own field alone. -/
example {w : Witness R} {permits : HostPermits} (facts : ProgramFacts R src) (covered : StepStaysCovered)
    (h : LandsAt w permits src env start received m) (so : DescribedSoFar (R := R) src env start received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
    (parts : PartsAt R src env start received m prior) :
    PlainPoints.LaunchFree (R.started src start received) env m ∧ Others.OthersLocal R src m prior ∧
      ArrivalsReached R src env start m prior ∧ R.DescribedBefore src env start (m :: prior) :=
  have here := local_of_prefix facts covered h so parts
  ⟨h.launchFree, here.others, here.incoming, prefix_description facts so calls here⟩

/-- **A strand that has just read what a run's members are given is described with
no arrival of its own**: its record, state and slots are those of the machine
before it. Of the run only its first statement is asked, and of the other strands
nothing about a launch: `PlainReady` is no premise. -/
example {w : Witness R} {permits : HostPermits} (covered : StepStaysCovered)
    (h : LandsAt w permits src env start received m) (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (comes : Reader.Prepares (m :: prior) s f) (launch : SiteSteps.RunLaunch R src f) :
    f.readAct = f.act ∧ StepKeepsArrival R src m prior s f ∧ Others.OthersLocal R src m prior :=
  ⟨Others.read_ready h ready, SiteSteps.prepares h covered so ready comes launch, Others.others_local h covered so⟩

/-- What the last step did to the shared objects, atomic completion and creation
included, comes from the same evidence and the description of its source. -/
example {w : Witness R} {permits : HostPermits} {m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (h : LandsAt w permits src env start received m) (covered : StepStaysCovered)
    (expressions : ExpressionsTake R src env start m0 before)
    (so : DescribedSoFar (R := R) src env start received m (m0 :: before)) :
    ObjectPrefix.ObjectStep R src env m m0 before ∧ EdgeLeaves m0 m :=
  ⟨ObjectStates.objectStep h covered expressions so, edge_leaves h so.execution⟩

/-- What a row passes the function it enters, from the steps that led to its machine
and its own row's execution. -/
example {w : Witness R} {permits : HostPermits} (h : RunsAt w permits src env start received m) :
    RowPassesArguments R src env start m prior :=
  passes_at h prior

/-- One step more: the source's row, the whole edge with the bodies it enters and
the other sources of a step there give the evidence at the next machine. -/
example {C P Ty : Type} [Code C P] [DecidableEq Ty] {Q : Realized C P Ty} {a b : Machine P} {from_ : StepSource}
    (reached : Q.run.Reached a) (runs : ∀ u, UpTo Q.code Q.env a u → Q.run.AgreedRun u) (edge : Q.run.Edge a from_ b)
    (step : stepAt Q.code Q.env a from_ = some b)
    (others : ∀ u from', Reaches Q.code Q.env (Machine.start Q.code) u → stepAt Q.code Q.env u from' = some b →
      Q.Landed u ∧ Q.run.Reached u) : Q.Landed b ∧ Q.run.EntryNodes b :=
  ⟨Realized.Landed.step reached runs edge step others, edge.entries⟩

end Arrivals

/-! ## Objects -/

section Objects

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m m' : Machine SourcePt} {prior : List (Machine SourcePt)} {o : ObjId} {ty : (R.setting src).Ty} {own : R.BodyTy}
    {sp : SourceStateParams (R.setting src)} {tc : TypeCells R.BodyTy}

/-- The step that completes an atomic statement. Nothing is asked of the value
while the statement held the object. -/
example (types : TypesMatch sp tc (R.ownType src))
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {from_ : StepSource} (step : stepAt (R.started src start received) env m from_ = some m') (there : m.obj? o ≠ none)
    {y : Strand SourcePt} (mem : y ∈ m.strands) (held : o ∈ y.holding)
    (back : ObjectPrefix.HandsBack R src (m :: prior) m' o) (type : R.ownType src ty = some own)
    (waits : ObjectPrefix.WaitsAs R src (m :: prior) o own) : R.StateMeets src m' o ty :=
  ObjectPrefix.preserved_at types reach step there (fun unheld => absurd held (unheld y mem)) (fun _ _ _ _ => back)
    type waits fun unheld => absurd held (unheld y mem)

/-- While a strand holds the object nothing is asked of its value. -/
example {y : Strand SourcePt} (mem : y ∈ m.strands) (held : o ∈ y.holding) : R.StateMeets src m o ty :=
  fun unheld => absurd held (unheld y mem)

/-- The guards of an execution that has ended, where no strand has a row to
execute. -/
example (ended : m.ended.isSome = true) (ex : Execution (R.started src start received) env (m :: prior))
    (objects : R.ObjectStatesHold src env start (m :: prior)) (counted : ∀ n ∈ prior, HandlesCountedIn n)
    (guards : ∀ s f st callers primary header seen next, m.strand? s = some st → st.pending = [] →
      st.mode = .atomic primary header seen next → st.frames = f :: callers →
        ObjectPrefix.GuardOpens R src env start m prior f st (header.held primary)) :
    (∀ s f, ¬ Ready m s f) ∧ GuardedStates R src m :=
  ⟨fun _ _ ready => absurd (ended.symm.trans (congrArg Option.isSome ready.1)) (by simp),
    ObjectPrefix.guarded_at ex objects counted guards⟩

end Objects

/-! ## The overlap case's site -/

open MemberStacks SiteHistory Probe.ReaderConditions
open StrandLocal (SameOn)
open SitePlaces (AboveOrigin)

def code : SiteCode := ⟨{ source := overlapCaseSource, params := listedParams }, overlapCaseSites⟩

def subject : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩

private theorem all_some {α : Type} {o : Option α} {p : α → Bool} {a : α} (h : o.all p = true) (eq : o = some a) :
    p a = true := by
  subst eq
  exact h

private theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem all_calls : (overlapCaseSites.all fun s => (overlapCaseSource.fn? s.fn).all fun f =>
    s.positions.all fun p => (posInfo f p).all fun pi => callStatement listedParams overlapCaseSource pi.stmt) = true := by
  decide +kernel

theorem calls : SitesRunCalls code := by
  intro s hs
  have hs : s ∈ overlapCaseSites := hs
  refine ⟨?_, fun f fn p hp pi info => ?_⟩
  · obtain rfl := List.mem_singleton.mp (show s ∈ [({ fn := "main", first := [2], count := 2 } : SourceSite)] from hs)
    rfl
  · have here := all_some (List.all_eq_true.mp all_calls s hs) fn
    exact all_some (p := fun pi => callStatement listedParams overlapCaseSource pi.stmt)
      (List.all_eq_true.mp here p hp) info

private theorem derived : ∀ s ∈ overlapCaseSites, s ∈ sitesOf listedParams overlapCaseSource := by
  decide +kernel

theorem formed : SitesFormed code := fun s hs => sitesFormed_of_sitesOf code.base s (derived s hs)

private theorem accepts : sourceRejections listedParams overlapCaseSource firstCaseTyping = [] := by
  decide +kernel

private theorem once : firstCaseTyping.SettlesAsRows listedParams overlapCaseSource := by
  intro pt k b h
  have h : none = some b := h
  cases h

theorem rows (env : Env) : SourceRows subject env :=
  .of_calls (ty := firstCaseTyping) calls accepts formed (listed_texts _) once

/-- The machine after `k` steps of the entry's strand. -/
def after (c : Started SiteCode) (env : Env) : Nat → Option (Machine SourcePt)
  | 0 => some (Machine.start c)
  | k + 1 => (after c env k).bind fun m => stepAt c env m (.strand [])

private theorem after_reaches {c : Started SiteCode} {env : Env} : ∀ {k : Nat} {m : Machine SourcePt},
    after c env k = some m → Reaches c env (Machine.start c) m
  | 0, m, h => by
    have h : some (Machine.start c) = some m := h
    rw [Option.some.inj h]
    exact .refl _
  | k + 1, m, h => by
    have h : ((after c env k).bind fun m => stepAt c env m (.strand [])) = some m := h
    obtain ⟨a, before, step⟩ := Option.bind_eq_some_iff.mp h
    exact (after_reaches before).tail step

/-- A step of a code within its first twenty that passes a test. -/
def passes (c : Started SiteCode) (env : Env) (test : Machine SourcePt → Machine SourcePt → Bool) : Bool :=
  (List.range 20).any fun k => (after c env k).any fun a => (stepAt c env a (.strand [])).any fun n => test a n

private theorem edge_of {c : Started SiteCode} {env : Env} {test : Machine SourcePt → Machine SourcePt → Bool}
    (h : passes c env test = true) :
    ∃ a n, Reaches c env (Machine.start c) a ∧ stepAt c env a (.strand []) = some n ∧
      test a n = true := by
  obtain ⟨_, _, found⟩ := List.any_eq_true.mp h
  obtain ⟨a, at_, found⟩ := any_some found
  obtain ⟨n, step, ok⟩ := any_some found
  exact ⟨a, n, after_reaches at_, step, ok⟩

def inOrder (m : Machine SourcePt) : Bool := m.members.all fun x => !x.2.taken

private theorem inOrder_iff {m : Machine SourcePt} : inOrder m = true ↔ NoneTaken m :=
  ⟨fun h x hx => by simpa using List.all_eq_true.mp h x hx,
    fun h => List.all_eq_true.mpr fun x hx => by simp [h x hx]⟩

/-! ### The launch in order -/

private def launches (a n : Machine SourcePt) : Bool :=
  inOrder n && (stepArrivals a n).any fun r => r.how == .enter && r.frame.point.callAct?.isSome

/-- The step that begins the site's members in order, read as `launched_at`
reads it. Of the rows it takes those of the steps up to the members' entry. -/
theorem launched : ∃ a n s x f0 callers site fn ms cells next, Reaches subject {} (Machine.start subject) a ∧
    stepAt subject {} a (.strand []) = some n ∧ NoneTaken n ∧
    LaunchStep subject.code {} a n s x f0 callers site fn ms cells next := by
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (c := subject) (env := {}) (test := launches) (by decide +kernel)
  obtain ⟨none_, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨arr, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨enter, member⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x, f0, callers, site, fn, ms, cells, next, launch⟩ :=
    launched_at ((rows {}).to n) reach step (.refl n) (inOrder_iff.mp none_) mem (beq_iff_eq.mp enter) member
  exact ⟨a, n, _, x, f0, callers, site, fn, ms, cells, next, reach, step, inOrder_iff.mp none_, launch⟩

/-! ### A member in order -/

private theorem readAct_of {g : Frame SourcePt} {act : ActId} (called : g.point.callAct? = some act) : g.readAct = act := by
  show g.point.callAct?.getD ((g.point.inside.map (·.base)).getD g.act) = act
  rw [called]
  rfl

/-- The caller a member's frame names, where it is not the frame's own
activation. -/
private def otherCaller (g : Frame SourcePt) : Bool := g.point.callAct?.any fun act => act != g.act

private def rowOf (c : Started SiteCode) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Option (Control SourcePt) :=
  (m.strand? s).bind fun st =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok _ _ ctl => some ctl
    | _ => none

private def callsNow (a _n : Machine SourcePt) : Bool :=
  inOrder a && (readyOf a).any fun x => otherCaller x.2 &&
    (rowOf subject a x.1 x.2).any fun | .call .. => true | _ => false

private theorem row_of {c : Started SiteCode} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {ctl : Control SourcePt}
    (h : rowOf c m s f = some ctl) : ∃ st store events, m.strand? s = some st ∧
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl := by
  obtain ⟨st, look, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i store events c row
    cases h
    exact ⟨st, store, events, look, row⟩
  · cases h

private theorem running_of {env : Env} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {st : Strand SourcePt}
    (reach : Reaches subject env (Machine.start subject) m) (ready : Ready m s f) (look : m.strand? s = some st) :
    RunningFrame subject env m s st f := by
  obtain ⟨live, st', look', _, owes, mode, frames⟩ := ready
  obtain rfl := Option.some.inj (look.symm.trans look')
  exact ⟨reach, live, look, owes, mode, frames⟩

/-- A member's call row: it reads the activation that reached the site, which
is not its own, and calls the statement's callee. -/
theorem member_calls : ∃ a s g act entry args h, Reaches subject {} (Machine.start subject) a ∧ SiteFrames a ∧
    Ready a s g ∧ g.point.callAct? = some act ∧ g.readAct = act ∧ g.act ≠ act ∧
    rowOf subject a s g = some (.call entry args [] (memberReturn code.base.params h g.point.fn g.point.pos act)) ∧
    code.MemberCallee g.point h := by
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (c := subject) (env := {}) (test := callsNow) (by decide +kernel)
  obtain ⟨none_, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨s, g⟩, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨other, calls_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨act, called, apart⟩ := any_some other
  obtain ⟨ctl, row, isCall⟩ := any_some calls_
  have ready := (readyOf_iff (strandIds_nodup reach)).mp mem
  have known : SourceRowsTo subject {} n := (rows {}).to n
  have frames := (good known reach (.step _ _ _ _ step (.refl n)) (inOrder_iff.mp none_)).siteFrames
    fun _ => MemberStacks.Stack.stand
  obtain ⟨st, store, events, look, ran⟩ := row_of row
  rcases (rows {}).member (running_of reach ready look) called ran with rfl | ⟨entry, args, h, rfl, _, callee⟩
  · cases isCall
  · exact ⟨a, s, g, act, entry, args, h, reach, frames, ready, called, readAct_of called,
      fun same => (bne_iff_ne.mp apart) same.symm, row, callee⟩

/-- `BoundAbove`, decided. -/
private def boundTest (e : Event) : Bool :=
  match e.kind with
  | .refBind (.binding a _) ts b => (ts ++ b.places).all fun p =>
      match p.root with
      | .binding a' _ => a'.1.isPrefixOf a.1
      | _ => true
  | _ => true

private theorem bound_of {e : Event} (h : boundTest e = true) : BoundAbove e := by
  intro r ts b kind a name eq p hp a' name' root
  subst eq
  simp only [boundTest, kind] at h
  have inside := List.all_eq_true.mp h p hp
  simp only [root] at inside
  exact List.isPrefixOf_iff_prefix.mp inside

/-- The step at which a member's frame returns, with `last` whether the
starter's frame is the one that goes on. -/
private def returns (last : Bool) (a n : Machine SourcePt) : Bool :=
  inOrder a && (n.ended.isNone && (a.trace.toList.all boundTest &&
    (readyOf a).any fun x => otherCaller x.2 && (x.2.point.returnsMember &&
      ((n.strand? x.1).map (·.steps) != (a.strand? x.1).map (·.steps) &&
        (readyOf n).any fun y => y.1 == x.1 && y.2.point.callAct?.isNone == last))))

private theorem ready_unique {m : Machine SourcePt} {s : StrandId} {f g : Frame SourcePt} (h : Ready m s f)
    (h' : Ready m s g) : f = g := by
  obtain ⟨_, x, look, _, _, _, _, frames⟩ := h
  obtain ⟨_, y, look', _, _, _, _, frames'⟩ := h'
  obtain rfl := Option.some.inj (look.symm.trans look')
  exact (List.cons.inj (frames.symm.trans frames')).1

/-- A member returns to the frame saved below it, which reads the activation
the member read: the next member's, and, after the last, the starter's. -/
theorem member_returns (last : Bool) : ∃ a n s g act f, Reaches subject {} (Machine.start subject) a ∧
    stepAt subject {} a (.strand []) = some n ∧ Ready a s g ∧ g.point.callAct? = some act ∧ g.act ≠ act ∧
    g.readAct = act ∧ Below code act g.point f ∧ Ready n s f ∧ f.readAct = act ∧
    f.point.callAct?.isNone = last ∧ SameOn (AboveOrigin act.1) a.store n.store := by
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (c := subject) (env := {}) (test := returns last) (by cases last <;> decide +kernel)
  obtain ⟨none_, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨live, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bound, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨s, g⟩, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨other, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨member, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨moved, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨s', y⟩, mem', ok⟩ := List.any_eq_true.mp ok
  obtain ⟨same, which⟩ := Bool.and_eq_true_iff.mp ok
  obtain rfl : s' = s := beq_iff_eq.mp same
  obtain ⟨act, called, apart⟩ := any_some other
  have ready := (readyOf_iff (strandIds_nodup reach)).mp mem
  have ready' := (readyOf_iff (strandIds_nodup (reach.tail step))).mp mem'
  obtain ⟨f, below, _, runs, store, _⟩ := return_step ((rows {}).to n) reach (inOrder_iff.mp none_) ready called member
    step (.refl n) (Option.isNone_iff_eq_none.mp live)
    (fun eq => (bne_iff_ne.mp moved) (congrArg (Option.map (·.steps)) eq))
    fun e he => bound_of (List.all_eq_true.mp bound e he)
  obtain rfl := ready_unique ready' runs
  exact ⟨a, n, _, g, act, _, reach, step, ready, called, fun eq => (bne_iff_ne.mp apart) eq.symm, readAct_of called,
    below, runs, below.reads, beq_iff_eq.mp which, store⟩

/-! ### After a launch -/

/-- The machine after `k` more steps of the entry's strand. -/
def onward (env : Env) (a : Machine SourcePt) : Nat → Option (Machine SourcePt)
  | 0 => some a
  | k + 1 => (onward env a k).bind fun m => stepAt subject env m (.strand [])

private theorem onward_reaches {env : Env} {a : Machine SourcePt} : ∀ {k : Nat} {m : Machine SourcePt},
    onward env a k = some m → Reaches subject env a m
  | 0, m, h => by
    have h : some a = some m := h
    rw [Option.some.inj h]
    exact .refl _
  | k + 1, m, h => by
    have h : ((onward env a k).bind fun m => stepAt subject env m (.strand [])) = some m := h
    obtain ⟨b, before, step⟩ := Option.bind_eq_some_iff.mp h
    exact (onward_reaches before).tail step

/-- The row a strand runs next launches the site. -/
private def launchRow (a : Machine SourcePt) : Bool :=
  (readyOf a).any fun x => (rowOf subject a x.1 x.2).any fun | .overlap .. => true | _ => false

private theorem launchRow_launches {env : Env} {a : Machine SourcePt} (reach : Reaches subject env (Machine.start subject) a)
    (h : launchRow a = true) : ¬ PlainPoints.LaunchFreeAt subject env a := by
  intro free
  obtain ⟨⟨s, f⟩, mem, ok⟩ := List.any_eq_true.mp h
  obtain ⟨ctl, row, launch⟩ := any_some ok
  obtain ⟨st, store, events, look, ran⟩ := row_of row
  cases ctl with
  | overlap ms cells next =>
    exact free s st f store events ms cells next (running_of reach ((readyOf_iff (strandIds_nodup reach)).mp mem) look) ran
  | _ => cases launch

/-- Each strand's record changed and there was no object, so the step left every
strand and object there was in the sense of `EdgeLeaves`. -/
private def allMoved (a n : Machine SourcePt) : Bool :=
  a.objects.isEmpty && n.strands.all fun y => (n.strand? y.id).map (·.steps) != (a.strand? y.id).map (·.steps)

private theorem moved_leaves {a n : Machine SourcePt} (h : allMoved a n = true) : EdgeLeaves a n := by
  obtain ⟨none_, all⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro s f st ready same _
    obtain ⟨_, y, found, _⟩ := ready
    obtain rfl : y.id = s := by simpa using List.find?_some (show n.strands.find? (·.id == s) = some y from found)
    exact absurd (congrArg (Option.map (·.steps)) same)
      (bne_iff_ne.mp (List.all_eq_true.mp all y (List.mem_of_find?_eq_some found)))
  · intro o there _
    refine absurd ?_ there
    show (a.objects.find? (·.1 == o)).map (·.2) = none
    rw [List.isEmpty_iff.mp none_]
    rfl

/-- A test of a step some steps past the machine where the site is launched in order. -/
private def pastLaunch (test : Machine SourcePt → Machine SourcePt → Bool) : Bool :=
  (List.range 20).any fun k => (after subject {} k).any fun a => launchRow a && (List.range 20).any fun i =>
    (onward {} a i).any fun b => (stepAt subject {} b (.strand [])).any fun n => test b n

private theorem past_of {test : Machine SourcePt → Machine SourcePt → Bool} (h : pastLaunch test = true) :
    ∃ a b n, Reaches subject {} (Machine.start subject) a ∧ launchRow a = true ∧ Reaches subject {} a b ∧
      stepAt subject {} b (.strand []) = some n ∧ test b n = true := by
  obtain ⟨_, _, found⟩ := List.any_eq_true.mp h
  obtain ⟨a, at_, found⟩ := any_some found
  obtain ⟨launch, found⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨_, _, found⟩ := List.any_eq_true.mp found
  obtain ⟨b, path, found⟩ := any_some found
  obtain ⟨n, step, ok⟩ := any_some found
  exact ⟨a, b, n, after_reaches at_, launch, onward_reaches path, step, ok⟩

/-- Past the launch step, and past a member's return to the next member or to the
starter, no history is `LaunchFree`: the premises of a description (`LandsAt`) hold
of no such machine, though no permission was taken. -/
theorem not_launchFree (test : Machine SourcePt → Machine SourcePt → Bool)
    (found : pastLaunch (fun b n => test b n && (inOrder n && allMoved b n)) = true) :
    ∃ b n, Reaches subject {} (Machine.start subject) b ∧ stepAt subject {} b (.strand []) = some n ∧ test b n = true ∧
      NoneTaken n ∧ ¬ PlainPoints.LaunchFree subject {} n ∧ EdgeLeaves b n := by
  obtain ⟨a, b, n, reach, launch, path, step, ok⟩ := past_of found
  obtain ⟨tested, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨none_, moved⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨b, n, reaches_append reach path, step, tested, inOrder_iff.mp none_, fun free => ?_, moved_leaves moved⟩
  refine launchRow_launches reach launch (free a ⟨reach, ?_⟩)
  cases path with
  | refl => exact ⟨n, _, step, .refl n⟩
  | step _ v _ from_ first rest => exact ⟨v, from_, first, rest.tail step⟩

/-- The launch in order. -/
theorem launch_edge : ∃ b n, Reaches subject {} (Machine.start subject) b ∧
    stepAt subject {} b (.strand []) = some n ∧ launches b n = true ∧ NoneTaken n ∧
    ¬ PlainPoints.LaunchFree subject {} n ∧ EdgeLeaves b n :=
  not_launchFree launches (by decide +kernel)

/-- A member's return, to the next member and to the starter. -/
theorem return_edge (last : Bool) : ∃ b n, Reaches subject {} (Machine.start subject) b ∧
    stepAt subject {} b (.strand []) = some n ∧ returns last b n = true ∧ NoneTaken n ∧
    ¬ PlainPoints.LaunchFree subject {} n ∧ EdgeLeaves b n :=
  not_launchFree (returns last) (by cases last <;> decide +kernel)

/-- So no arrival over the machine's own steps holds at such a machine. -/
example {Ty : Type} [DecidableEq Ty] {Q : Realized (Started SiteCode) SourcePt Ty} (code_ : Q.code = subject)
    (env_ : Q.env = {}) {n : Machine SourcePt} (h : ¬ PlainPoints.LaunchFree subject {} n) : ¬ Q.run.Arrived n := by
  intro arrived
  have free := launchFree_of_arrived arrived
  rw [code_, env_] at free
  exact h free

/-- The object states and the kept roots read an edge's structure alone, whichever
row it is of. -/
example {R : Reader} {src : SourceProgram} {b n : Machine SourcePt} {before : List (Machine SourcePt)}
    (edge : EdgeLeaves b n)
    (placed : ∀ s f st, Ready n s f → n.strand? s = b.strand? s → b.strand? s = some st →
      ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
        (R.reading src b before s f).place x.1 = some p →
          StrandLocal.Readable id s st.holding p.root ∨ StrandLocal.Readable id f.readAct.1 st.holding p.root) :
    (∀ s f, Ready n s f → n.strand? s = b.strand? s → ∃ Z : Root → Prop, SameOn Z b.store n.store ∧
      ∀ x, Z (.binding f.readAct x)) ∧
    ∀ o, b.obj? o ≠ none → (∀ y ∈ b.strands, o ∉ y.holding) → Kernel.UnheldStates.Left o b n :=
  ⟨fun _ _ ready same => (edge.kept placed ready same).imp fun _ all => ⟨all.1, all.2.1⟩, edge.objects⟩

/-! ### The first permission -/

private def takes (a n : Machine SourcePt) : Bool :=
  inOrder a && (!inOrder n && (readyOf a).any fun x => x.2.point.callAct?.isNone &&
    (rowOf subject a x.1 x.2).any fun | .overlap .. => true | _ => false)

/-- The machine before the first permission is taken has the frames of an
execution in order, and the row it executes next launches the site. The frames
come from the steps to `a`; the launch is the outgoing row's and is read apart. -/
theorem first_permission : ∃ a n s f st store events ms cells next site g last target,
    Reaches subject overlapTaken (Machine.start subject) a ∧ stepAt subject overlapTaken a (.strand []) = some n ∧
    NoneTaken a ∧ ¬ NoneTaken n ∧ SiteFrames a ∧ RunningFrame subject overlapTaken a s st f ∧
    execRow st.reach (Code.rowAt subject f.point f.act) a.store [] = .ok store events (.overlap ms cells next) ∧
    Launch code f.act ms next site g last target := by
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (c := subject) (env := overlapTaken) (test := takes) (by decide +kernel)
  obtain ⟨none_, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨taken, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨s, f⟩, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨plain, launch⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ctl, row, isLaunch⟩ := any_some launch
  have order := inOrder_iff.mp none_
  have ready := (readyOf_iff (strandIds_nodup reach)).mp mem
  obtain ⟨st, store, events, look, ran⟩ := row_of row
  have running := running_of reach ready look
  refine ⟨a, n, s, f, st, store, events, ?_⟩
  rcases (rows overlapTaken).plain running (Option.isNone_iff_eq_none.mp plain) ran with
    ⟨_, straight⟩ | ⟨ms, cells, next, site, g, last, target, rfl, _, _, made⟩
  · cases ctl with
    | overlap _ _ _ => exact False.elim straight
    | _ => cases isLaunch
  · refine ⟨ms, cells, next, site, g, last, target, reach, step, order, fun all => ?_,
      (good ((rows overlapTaken).to a) reach (.refl a) order).siteFrames (fun _ => MemberStacks.Stack.stand),
      running, ran, made⟩
    rw [inOrder_iff.mpr all] at taken
    cases taken

/-- The row of a launch, read as a step of the machine's own run, realizes no node,
so a premise that every executed row realizes one over that run holds of no
execution past it. Chapter 7 reads the launch over the run in order. -/
example {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap SourcePt Ty} {pr : Nat → Nat → Query Ty → Bool} : ∃ a st f out,
    RunningFrame subject overlapTaken a st.id st f ∧
    execRow st.reach (Code.rowAt subject f.point f.act) a.store [] = out ∧
    ∀ fn j before frames, ¬ stepRealizes tc val prog nodeOf pr fn j a.store f.act before frames out = true := by
  obtain ⟨a, _, s, f, st, store, events, ms, cells, next, _, _, _, _, _, _, _, _, _, running, ran, _⟩ := first_permission
  have look : a.strands.find? (·.id == s) = some st := running.2.2.1
  obtain rfl : st.id = s := by simpa using List.find?_some look
  exact ⟨a, st, f, _, running, ran, fun _ _ _ _ real => PlainPoints.overlap_unrealized real⟩

/-! ### A run that names references declared before it -/

/-- The case with each call given a reference variable declared before both. -/
def outerLines : List String := [
  "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  set slot^ = value;",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let left = 0_u64;",
  "  let right = 0_u64;",
  "  let l = &left;",
  "  let r = &right;",
  "  store(slot: l, value: 3_u64);",
  "  store(slot: r, value: 5_u64);",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

def outerItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes outerLines))

def outerSource : Source := readSource (.node "program" (CTree.toTreeList outerItems))

/-- The run of the two calls. -/
def outerSites : List SourceSite := [{ fn := "main", first := [4], count := 2 }]

def outerCode : SiteCode := ⟨{ source := outerSource, params := listedParams }, outerSites⟩

def outerSubject : Started SiteCode := ⟨outerCode, {}, EntryStart.formed_empty⟩

private theorem outer_derived : ∀ s ∈ outerSites, s ∈ sitesOf listedParams outerSource := by
  decide +kernel

-- For any source: checking the terms would otherwise unfold this one's tree.
private theorem formed_of {source : Source} {sites : List SourceSite} (derived : ∀ s ∈ sites, s ∈ sitesOf listedParams source) :
    SitesFormed ⟨{ source, params := listedParams }, sites⟩ := fun s hs =>
  sitesFormed_of_sitesOf { source, params := listedParams } s (derived s hs)

private theorem outer_formed : SitesFormed outerCode :=
  formed_of (source := outerSource) (sites := outerSites) outer_derived

/-- The entry's strand reads the references: at the run's first statement, which is
no atomic statement, its row goes on. -/
private def readsOuter (a _n : Machine SourcePt) : Bool :=
  (readyOf a).any fun x => x.1 == [] && (x.2.point.caller.isNone && ((outerCode.siteAt x.2.point).isSome &&
    ((outerSource.fns.all fun fn => Formed.prodAt fn.body x.2.point.pos != some "atomic_stmt") &&
      (rowOf outerSubject a x.1 x.2).any fun | .goto _ => true | _ => false)))

/-- **The executed step to the launch keeps the arrival.** For every reader of this
program's code, the machine after the step is one at which a strand stands before a
launch (`Reader.Prepares`), and the step is of the kind `StepKeepsArrival` asks.
The step, its row and the launch point are the program's own; what is assumed is
the reader's acceptance and laws, and nothing of the machine. -/
theorem outer_keeps {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    (same : R.started src start received = outerSubject) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (validity : ReadsTrace (R.setting src) (R.history src)) :
    ∃ a n earlier s f, Execution (R.started src start received) {} (n :: a :: earlier) ∧ Ready n s f ∧
      Reader.Prepares (n :: a :: earlier) s f ∧ ¬ Others.PlainReady n ∧ StepKeepsArrival R src n (a :: earlier) s f := by
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (c := outerSubject) (env := {}) (test := readsOuter) (by decide +kernel)
  obtain ⟨⟨s, g⟩, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨entry, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨plain, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨site, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨waits, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain rfl : s = [] := beq_iff_eq.mp entry
  obtain ⟨ctl, row, goes⟩ := any_some ok
  have ready := (readyOf_iff (strandIds_nodup reach)).mp mem
  have plain : g.point.caller = none := Option.isNone_iff_eq_none.mp plain
  obtain ⟨st, store, events, look, ran⟩ := row_of row
  have code_ : R.code src = outerCode := congrArg Started.code same
  have source_ : R.source src = outerSource := congrArg (fun c : SiteCode => c.base.source) code_
  have site : ((R.code src).siteAt g.point).isSome = true := by rw [code_]; exact site
  rw [← same] at reach step ran
  cases ctl with
  | goto q =>
    obtain ⟨earlier, ex0⟩ := execution_of_reaches reach
    have ex : Execution (R.started src start received) {} (n :: a :: earlier) := ⟨⟨_, step⟩, ex0⟩
    have by_ := SiteSteps.prepared_of (sc := R.code src) (fun _ _ => rfl) ready plain look ran site step
    have there := goto_ready ready look ran step
    obtain ⟨refs, point⟩ := by_.point
    have role : q.caller = some (.launch none refs g.point.inside) := congrArg SourcePt.caller point
    have uncalled : q.callAct? = none := by simp only [SourcePt.callAct?, role]
    have comes : Reader.Prepares (n :: a :: earlier) [] { g with point := q } := by
      rcases same_or_arrives ex there with ⟨a', _, eq, before, _⟩ | ⟨_, _, _, _, _, member⟩ | comes | arrives
      · obtain ⟨rfl, _⟩ := List.cons.inj eq
        have eq := congrArg (fun f : Frame SourcePt => f.point.caller) (ready_unique ready before)
        have eq : g.point.caller = q.caller := eq
        rw [plain, role] at eq
        cases eq
      · have member : q.callAct?.isSome = true := member
        rw [uncalled] at member
        cases member
      · exact comes
      · obtain ⟨_, _, _, _, _, away⟩ := arrives
        exact absurd ⟨none, refs, g.point.inside, role⟩ away
    refine ⟨a, n, earlier, [], _, ex, there, comes, fun all => ?_,
      SiteSteps.keeps_prepared accepts reads laws validity (by rw [code_]; exact outer_formed) ex by_ (fun fn hf _ => ?_)
        comes.1⟩
    · have none_ : q.caller = none := all _ _ there
      rw [role] at none_
      cases none_
    · rw [source_] at hf
      have here := bne_iff_ne.mp (List.all_eq_true.mp waits fn hf)
      have pos : q.pos = g.point.pos := by
        have pos := congrArg SourcePt.pos point
        exact pos
      show Formed.prodAt fn.body q.pos ≠ some "atomic_stmt"
      rw [pos]
      exact here
  | _ => cases goes

-- Without a reference declared before the run there is no such step: the first
-- case launches its site from the statement itself.
#guard (List.range 20).all fun k => (after subject {} k).all fun a => (readyOf a).all fun x =>
  x.2.point.caller.isNone || x.2.point.callAct?.isSome

-- The controls: no step in order takes the permission, and where it is taken no
-- step begins the members in order.
#guard !passes subject {} takes
#guard !passes subject overlapTaken launches

#print axioms Kernel.DescribeProof.prefix_pieces
#print axioms Kernel.DescribeProof.prefixes_described
#print axioms Kernel.DescribeProof.ObjectPrefix.guarded_at
#print axioms Kernel.DescribeProof.local_of_prefix
#print axioms Kernel.DescribeProof.landed_guards
#print axioms Kernel.DescribeProof.SiteSteps.prepares
#print axioms outer_keeps
#print axioms launch_edge
#print axioms return_edge
#print axioms member_returns
#print axioms first_permission

end PrefixDescription

namespace Kernel.DescribeProof.MemberStacks

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof RowReasons SourceJoins

variable {b : Started SiteCode} {env : Env} {last : Machine SourcePt} {ty : SourceTyping}

private def ReadsHere (b : Started SiteCode) (env : Env) (last : Machine SourcePt) :=
  ∀ u, PassesThrough b env last u → ∀ s st f, RunningFrame b env u s st f → f.readAct = f.act

private theorem noFirst {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {e : SourcePt × List (String × Held)} {es : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt}
    (limit : NoneTaken last) (live : last.ended = none) (own : ReadsHere b env last)
    (taken : StepTaken b env last m s) (running : RunningFrame b env m s st f)
    (fr : st.frames = f :: fs) (home : f.act.1 = f.origin)
    (row : execRow st.reach (Code.rowAt b f.point f.act) m.store [] =
      .ok store events (.overlap (e :: es) cells next)) (reads : ∀ a, PointReading.act e.1 a = f.act) : False := by
  obtain ⟨reach, n, step, rest⟩ := taken
  obtain ⟨_, here, lookup, pending, mode, _⟩ := running
  have id_ := Lineage.foundId lookup
  subst s
  obtain ⟨_, _, ok⟩ := stepBy_next step
  obtain ⟨_, ⟨y, found, active⟩, room⟩ := stepStrand_next_shape ok
  have eq : y = st := Option.some.inj (found.symm.trans lookup)
  subst y
  have launch : Launch.Running b env m st f fs store events (.overlap (e :: es) cells next) :=
    ⟨here, lookup, active, room, pending, mode, fr, row⟩
  have reached := reach.tail (s := .strand st.id) step
  have noneN : NoneTaken n := fun x hx => limit x (members_of_reaches reached rest hx)
  have choice := ((InOrder.launch_choice launch step rfl).mp noneN).2
  have after := (Launch.orderedLaunch (Launch.reachedValid reach) launch choice step).2
  have same := own n ⟨reached, rest⟩ st.id _ (Launch.childFrame f.origin (m.counts f.origin).started e)
    ⟨reached, Lineage.openOfReaches rest live, after, pending, mode, _, rfl⟩
  have bad : f.act.1 = f.origin ++ [(m.counts f.origin).started] :=
    congrArg Prod.fst ((reads (f.origin ++ [(m.counts f.origin).started], 0)).symm.trans same)
  rw [home] at bad
  have len := congrArg List.length bad
  simp at len

private theorem next_base (w : MemberAt) (q : SourcePt) (a : ActId) : PointReading.act (w.next q) a = w.base := by
  unfold MemberAt.next
  split
  · split <;> rfl
  · rfl

private theorem firstReads (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId)
    (outside : pt.inside = none) :
    RowFinishes (fun ctl => match ctl with
      | .overlap es _ next => next.caller = none ∧ ∀ e ∈ es, ∀ a, PointReading.act e.1 a = act
      | _ => True) (siteRow prm src s pt act) := by
  unfold siteRow
  rw [outside]
  split
  · exact .outside _
  · split
    · split
      · split
        · exact .outside _
        · rename_i ms launch
          split
          · exact .outside _
          · refine .finish _ ⟨rfl, fun e mem => ?_⟩
            obtain ⟨_, _, made⟩ := SourceCopies.mapM_ok_mem launch e mem
            unfold siteMember at made
            repeat' split at made
            all_goals first
              | (cases made; done)
              | (cases made; intro a; rfl)
              | (cases made; intro a; exact next_base _ _ a)
      · exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
    · split
      · refine .finish _ ⟨rfl, fun e mem => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        exact next_base _ _
      · exact .outside _

private theorem outsideOfBare {c : SiteCode} {pt : SourcePt} (h : Bare c pt) : pt.inside = none := by
  rcases h with plain | ⟨_, _, role, _⟩
  · simp only [SourcePt.inside, plain]
  · simp only [SourcePt.inside, role]

private theorem bareKept
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (limit : NoneTaken last) (live : last.ended = none) (own : ReadsHere b env last) :
    Keeps (fun g _ => Bare b.code g.point) b env last where
  same := by
    intro g g' below _ point h
    change Bare b.code g'.point
    rw [point]
    exact h
  entry := by
    intro g below pt
    change Bare b.code g.point
    rw [pt]
    exact Or.inl b.code.entry_caller
  rows := by
    intro m s st f callers store events ctl taken running fr home point row
    change Bare b.code f.point at point
    have free : ∀ q, Bare b.code q → BeginsAny (fun g _ => Bare b.code g.point) q := by
      intro q h g below eq
      change Bare b.code g.point
      rw [eq]
      exact h
    cases site : b.code.siteAt f.point with
    | some site' =>
      have at_ : (Code.rowAt b f.point f.act : Row SourcePt) =
          siteRow b.code.base.params b.code.base.source site' f.point f.act := by
        show b.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site]
      have ran := row
      rw [at_] at row
      have outside := outsideOfBare point
      rcases own_execRow_finishes _ (siteRow_controls site f.act) row with ⟨ms, cells, next, rfl⟩ | ⟨refs, rfl, there⟩
      · obtain ⟨plain, reads⟩ := own_execRow_finishes _ (firstReads _ _ _ _ _ outside) row
        cases ms with
        | cons e es => exact (noFirst limit live own taken running fr home ran (reads e List.mem_cons_self)).elim
        | nil =>
          exact .inr ⟨[], cells, next, rfl, fun _ _ _ g _ eq => free next (.inl plain) g callers eq,
            fun _ g _ eq rest => ⟨free next (.inl plain) g callers eq, rest⟩⟩
      · rw [outside] at there ⊢
        exact .inl (fun _ _ _ g _ eq => free _ (.inr ⟨_, refs, rfl, there⟩) g callers eq)
    | none =>
      have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
      have good : b.code.Good f.point := by
        obtain ⟨reach, _, found, _, _, _, frames⟩ := running
        exact (SourceStops.settled settle reach st (List.mem_of_find?_eq_some found)).1 f
          (by rw [frames]; exact List.mem_cons_self)
      have straight : ctl.Straight := by
        rcases b.code.rowAt_straight f.point f.act with straight | ⟨_, launched, _⟩
        · exact own_execRow_finishes st.reach straight row
        · rw [site] at launched
          cases launched
      have role : f.point.caller = none := by
        rcases point with plain | ⟨_, _, _, launched⟩
        · exact plain
        · rw [site] at launched
          cases launched
      have at_ : (Code.rowAt b f.point f.act : Row SourcePt) = b.code.plainRow f.point f.act := by
        show b.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site, role]
      rw [at_] at row
      have ends := (plainRow_ends texts role (fun _ _ _ fn info rows =>
        rows_stand accepts texts once (good_steady good role) fn info rows) f.act).exec row
      exact .inl (leads_of_settled ends straight free fun q bare _ _ _ g _ eq => free q bare g callers eq)

theorem storeAtOwnReads
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (reach : Reaches b env (Machine.start b) last)
    (limit : NoneTaken last) (live : last.ended = none) (own : ReadsHere b env last) :
    (last.asStatements b.code).store = last.store := by
  have h := goodFor (bareKept accepts formed texts once limit live own) reach (.refl _) limit
  have plain : ∀ st ∈ last.strands, ∀ f ∈ st.frames, f.point.inside = none := by
    intro st mem f hf
    obtain ⟨pre, post, eq⟩ := List.append_of_mem hf
    have suffix : f :: post <:+ st.frames := ⟨pre, eq.symm⟩
    exact outsideOfBare (c := b.code) (Stacked.suffix suffix (h.stands st mem).stack).1
  unfold Machine.asStatements
  split
  · rfl
  · rw [Machine.asSource_plain plain]

#print axioms storeAtOwnReads

end Kernel.DescribeProof.MemberStacks
