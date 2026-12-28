import Fixtures.ReaderConditions
import Whitefoot.SourceSitesFormed
import Whitefoot.DescribeProof.Prefix

/-!
# One execution prefix, applied

The first part applies the results of `DescribeProof/Prefix.lean` and
`ObjectPrefix.lean` at each way a strand arrives, from hypotheses that name the
one execution. The second part constructs, on executed prefixes of the first
overlap case, what those results take of a site: the step that launches its
members, a member that calls in order, a member's return to the next member and
to the starter, and the first step that takes the site's permission.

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
    (here : LocalAt R src env start received m []) : R.DescribedBefore src env start [m] := by
  have so : DescribedSoFar (R := R) src env start received m [] := ⟨ex, order, fun ms sub => by
    rw [List.suffix_nil.mp sub]
    exact True.intro⟩
  exact prefix_description facts so (fun _ _ sub => absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)) here

/-- One step later the entry's own calls are used, and not the new machine's. -/
example (facts : ProgramFacts R src) (ex : Execution (R.started src start received) env [n, m]) (order : NoneTaken n)
    (first : LocalAt R src env start received m []) (calls : CallsTake R src env start m [])
    (here : LocalAt R src env start received n [m]) : R.DescribedBefore src env start [n, m] := by
  have so : DescribedSoFar (R := R) src env start received m [] :=
    ⟨(execution_tail ex).2, noneTaken_before ex order, fun ms sub => by
      rw [List.suffix_nil.mp sub]
      exact True.intro⟩
  have before := prefix_description facts so
    (fun _ _ sub => absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)) first
  refine prefix_description facts ⟨ex, order, before⟩ (fun k later sub => ?_) here
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact calls
  · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)

/-- A machine whose next step takes a permission is described from the steps
before it. The step is no input. -/
example {later : Machine SourcePt} {from_ : StepSource} (facts : ProgramFacts R src)
    (ex : Execution (R.started src start received) env (m :: prior)) (order : NoneTaken m)
    (_step : stepAt (R.started src start received) env m from_ = some later) (_taken : ¬ NoneTaken later)
    (past : ∀ u v from_, Reaches (R.started src start received) env (Machine.start (R.started src start received)) u →
      stepAt (R.started src start received) env u from_ = some v →
      Reaches (R.started src start received) env v m → ∀ ys, Execution (R.started src start received) env (u :: ys) →
        R.Described src env start (u :: ys) ∧ CallsTake R src env start u ys)
    (here : DescribedSoFar (R := R) src env start received m prior → LocalAt R src env start received m prior) :
    R.Described src env start (m :: prior) :=
  description_step facts ex order past here _ (List.suffix_refl _)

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

theorem calls : CallRuns code := by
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
def after (env : Env) : Nat → Option (Machine SourcePt)
  | 0 => some (Machine.start subject)
  | k + 1 => (after env k).bind fun m => stepAt subject env m (.strand [])

private theorem after_reaches {env : Env} : ∀ {k : Nat} {m : Machine SourcePt}, after env k = some m →
    Reaches subject env (Machine.start subject) m
  | 0, m, h => by
    have h : some (Machine.start subject) = some m := h
    rw [Option.some.inj h]
    exact .refl _
  | k + 1, m, h => by
    have h : ((after env k).bind fun m => stepAt subject env m (.strand [])) = some m := h
    obtain ⟨a, before, step⟩ := Option.bind_eq_some_iff.mp h
    exact (after_reaches before).tail step

/-- A step of the case within its first twenty that passes a test. -/
def passes (env : Env) (test : Machine SourcePt → Machine SourcePt → Bool) : Bool :=
  (List.range 20).any fun k => (after env k).any fun a => (stepAt subject env a (.strand [])).any fun n => test a n

private theorem edge_of {env : Env} {test : Machine SourcePt → Machine SourcePt → Bool} (h : passes env test = true) :
    ∃ a n, Reaches subject env (Machine.start subject) a ∧ stepAt subject env a (.strand []) = some n ∧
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
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (env := {}) (test := launches) (by decide +kernel)
  obtain ⟨none_, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨arr, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨enter, member⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x, f0, callers, site, fn, ms, cells, next, launch⟩ :=
    launched_at ((rows {}).to n) reach step (.refl n) (inOrder_iff.mp none_) mem (beq_iff_eq.mp enter) member
  exact ⟨a, n, _, x, f0, callers, site, fn, ms, cells, next, reach, step, inOrder_iff.mp none_, launch⟩

/-! ### A member in order -/

private theorem readAct_of {g : Frame SourcePt} {act : ActId} (called : g.point.callAct? = some act) : g.readAct = act := by
  show g.point.callAct?.getD g.act = act
  rw [called]
  rfl

/-- The caller a member's frame names, where it is not the frame's own
activation. -/
private def otherCaller (g : Frame SourcePt) : Bool := g.point.callAct?.any fun act => act != g.act

private def rowOf (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Option (Control SourcePt) :=
  (m.strand? s).bind fun st =>
    match execRow st.reach (Code.rowAt subject f.point f.act) m.store [] with
    | .ok _ _ ctl => some ctl
    | _ => none

private def callsNow (a _n : Machine SourcePt) : Bool :=
  inOrder a && (readyOf a).any fun x => otherCaller x.2 &&
    (rowOf a x.1 x.2).any fun | .call .. => true | _ => false

private theorem row_of {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {ctl : Control SourcePt}
    (h : rowOf m s f = some ctl) : ∃ st store events, m.strand? s = some st ∧
      execRow st.reach (Code.rowAt subject f.point f.act) m.store [] = .ok store events ctl := by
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
    rowOf a s g = some (.call entry args [] (memberReturn code.base.params h g.point.fn g.point.pos act)) ∧
    code.MemberCallee g.point h := by
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (env := {}) (test := callsNow) (by decide +kernel)
  obtain ⟨none_, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨s, g⟩, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨other, calls_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨act, called, apart⟩ := any_some other
  obtain ⟨ctl, row, isCall⟩ := any_some calls_
  have ready := (readyOf_iff (strandIds_nodup reach)).mp mem
  have known : SourceRowsTo subject {} n := (rows {}).to n
  have frames := (good known reach (.step _ _ _ _ step (.refl n)) (inOrder_iff.mp none_)).siteFrames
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
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (env := {}) (test := returns last) (by cases last <;> decide +kernel)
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

/-! ### The first permission -/

private def takes (a n : Machine SourcePt) : Bool :=
  inOrder a && (!inOrder n && (readyOf a).any fun x => x.2.point.callAct?.isNone &&
    (rowOf a x.1 x.2).any fun | .overlap .. => true | _ => false)

/-- The machine before the first permission is taken has the frames of an
execution in order, and the row it executes next launches the site. The frames
come from the steps to `a`; the launch is the outgoing row's and is read apart. -/
theorem first_permission : ∃ a n s f st store events ms cells next site g last target,
    Reaches subject overlapTaken (Machine.start subject) a ∧ stepAt subject overlapTaken a (.strand []) = some n ∧
    NoneTaken a ∧ ¬ NoneTaken n ∧ SiteFrames a ∧ RunningFrame subject overlapTaken a s st f ∧
    execRow st.reach (Code.rowAt subject f.point f.act) a.store [] = .ok store events (.overlap ms cells next) ∧
    Launch code f.act ms next site g last target := by
  obtain ⟨a, n, reach, step, ok⟩ := edge_of (env := overlapTaken) (test := takes) (by decide +kernel)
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
    ⟨_, straight⟩ | ⟨ms, cells, next, site, g, last, target, rfl, _, made⟩
  · cases ctl with
    | overlap _ _ _ => exact False.elim straight
    | _ => cases isLaunch
  · refine ⟨ms, cells, next, site, g, last, target, reach, step, order, fun all => ?_,
      (good ((rows overlapTaken).to a) reach (.refl a) order).siteFrames, running, ran, made⟩
    rw [inOrder_iff.mpr all] at taken
    cases taken

/-- The row of a launch realizes no node, so a premise that every executed row
realizes one holds of no execution past it. -/
example {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap SourcePt Ty} {pr : Nat → Nat → Query Ty → Bool} : ∃ a st f out,
    RunningFrame subject overlapTaken a st.id st f ∧
    execRow st.reach (Code.rowAt subject f.point f.act) a.store [] = out ∧
    ∀ fn j before frames, ¬ stepRealizes tc val prog nodeOf pr fn j a.store f.act before frames out = true := by
  obtain ⟨a, _, s, f, st, store, events, ms, cells, next, _, _, _, _, _, _, _, _, _, running, ran, _⟩ := first_permission
  have look : a.strands.find? (·.id == s) = some st := running.2.2.1
  obtain rfl : st.id = s := beq_iff_eq.mp (List.find?_some look)
  exact ⟨a, st, f, _, running, ran, fun _ _ _ _ real => PlainPoints.overlap_unrealized real⟩

-- The controls: no step in order takes the permission, and no member's frame
-- returns before the site is launched.
#guard !passes {} takes
#guard !passes overlapTaken launches

#print axioms Kernel.DescribeProof.prefix_pieces
#print axioms Kernel.DescribeProof.prefixes_described
#print axioms Kernel.DescribeProof.ObjectPrefix.guarded_at
#print axioms member_returns
#print axioms first_permission

end PrefixDescription
