import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.PremiseWalk
import Fixtures.MemberOrigins

/-! # The frozen object at the return from an inner site, over every path (#1131)

`JoinHandle` in `MemberOrigins.lean` runs the example on two schedules.
Here Lean proves its premises and conclusions over every path. Every machine
on a path from the start to the committed join has a trace that is a prefix
of the join's trace (`prefix_of_reaches`), so a walk that follows only such
machines visits every machine the premises quantify over
(`prefixWalk_reaches`). The kernel evaluates that walk (`decide +kernel`),
testing at each machine the forms of the per-machine premises
(`PremiseForms.lean`), the run alone of each member a step starts, and that
a step outside the starter keeps the frozen value.
-/

namespace Probe.JoinHandleProof

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.MemberOrigins

/-! ## Walks restricted to a prefix of one trace -/

section
variable {C P : Type} [Code C P]

/-- Every machine reached from `m` within `n` steps whose trace is a prefix
of `target` passes `node`. A step whose trace leaves the prefix is not
followed. -/
def prefixWalk (c : C) (env : Env) (node : Machine P → Bool) (target : List Event) :
    Nat → Machine P → Bool
  | 0, _ => false
  | n + 1, m => node m && (stepSources m).all fun src =>
      match stepAt c env m src with
      | none => true
      | some m' => !m'.trace.toList.isPrefixOf target || prefixWalk c env node target n m'

/-- A machine reached from the walk's start, whose trace is a prefix of the
target, passes the walk's test. -/
theorem prefixWalk_reaches {c : C} {env : Env} {node : Machine P → Bool} {target : List Event}
    {m u : Machine P} (path : Reaches c env m u) :
    ∀ {n : Nat}, prefixWalk c env node target n m = true → Reaches c env (Machine.start c) m →
      u.trace.toList <+: target → node u = true := by
  induction path with
  | refl =>
    intro n walked _ _
    cases n with
    | zero => simp [prefixWalk] at walked
    | succ n =>
      simp only [prefixWalk, Bool.and_eq_true] at walked
      exact walked.1
  | step m m' m'' src first rest ih =>
    intro n walked reached pre
    cases n with
    | zero => simp [prefixWalk] at walked
    | succ n =>
      simp only [prefixWalk, Bool.and_eq_true, List.all_eq_true] at walked
      have reached' : Reaches c env (Machine.start c) m' := reached.tail first
      have isPre : m'.trace.toList.isPrefixOf target = true :=
        List.isPrefixOf_iff_prefix.mpr ((prefix_of_reaches reached' rest).trans pre)
      have each := walked.2 src (source_of_stepAt first)
      simp only [first, isPre, Bool.not_true, Bool.false_or] at each
      exact ih each reached' pre

/-- Each machine of strand `y`'s run alone from `m`, within `n` steps,
passes `node`, and the run ends within them. -/
def soloWalk (c : C) (env : Env) (y : StrandId) (node : Machine P → Bool) :
    Nat → Machine P → Bool
  | 0, _ => false
  | n + 1, m => node m &&
      match stepBy c env m y with
      | none => true
      | some m' => soloWalk c env y node n m'

theorem soloWalk_alone {c : C} {env : Env} {y : StrandId} {node : Machine P → Bool}
    {inside : Machine P → Prop} {m u : Machine P} (path : StepsAlone c env y inside m u) :
    ∀ {n : Nat}, soloWalk c env y node n m = true → node u = true := by
  induction path with
  | refl =>
    intro n walked
    cases n with
    | zero => simp [soloWalk] at walked
    | succ n =>
      simp only [soloWalk, Bool.and_eq_true] at walked
      exact walked.1
  | step m m' m'' _ first _ ih =>
    intro n walked
    cases n with
    | zero => simp [soloWalk] at walked
    | succ n =>
      simp only [soloWalk, Bool.and_eq_true, first] at walked
      exact ih walked.2

theorem foldl_none {c : C} {env : Env} : ∀ (sched : List StrandId),
    sched.foldl (fun (m : Option (Machine P)) s => m.bind fun x => stepBy c env x s) none = none
  | [] => rfl
  | _ :: rest => foldl_none rest

theorem foldl_reaches {c : C} {env : Env} : ∀ (sched : List StrandId) {a b : Machine P},
    sched.foldl (fun (m : Option (Machine P)) s => m.bind fun x => stepBy c env x s) (some a) =
      some b → Reaches c env a b
  | [], a, b, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    exact .refl _
  | s :: rest, a, b, h => by
    change List.foldl (fun (m : Option (Machine P)) s => m.bind fun x => stepBy c env x s)
      (stepBy c env a s) rest = some b at h
    cases e : stepBy c env a s with
    | none =>
      rw [e, foldl_none] at h
      cases h
    | some a' =>
      rw [e] at h
      exact .step _ a' _ (.strand s) e (foldl_reaches rest h)

theorem reaches_append {c : C} {env : Env} {a b d : Machine P} (ab : Reaches c env a b)
    (bd : Reaches c env b d) : Reaches c env a d := by
  induction ab with
  | refl => exact bd
  | step _ _ _ _ h _ ih => exact .step _ _ _ _ h (ih bd)

/-- Strand `y`'s steps alone from `m` while `inside` holds, at most `n`. -/
def runWhile (c : C) (env : Env) (y : StrandId) (inside : Machine P → Bool) :
    Nat → Machine P → Machine P
  | 0, m => m
  | n + 1, m =>
    if inside m then
      match stepBy c env m y with
      | some m' => runWhile c env y inside n m'
      | none => m
    else m

theorem runWhile_alone {c : C} {env : Env} {y : StrandId} {inside : Machine P → Bool} :
    ∀ (n : Nat) (m : Machine P),
      StepsAlone c env y (fun a => inside a = true) m (runWhile c env y inside n m)
  | 0, m => .refl m
  | n + 1, m => by
    simp only [runWhile]
    split
    · rename_i hin
      split
      · rename_i m' hstep
        exact .step _ _ _ hin hstep (runWhile_alone n m')
      · exact .refl m
    · exact .refl m

theorem alone_weaken {c : C} {env : Env} {y : StrandId} {p q : Machine P → Prop}
    (pq : ∀ a, p a → q a) {m u : Machine P} (h : StepsAlone c env y p m u) :
    StepsAlone c env y q m u := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hin hstep _ ih => exact .step _ _ _ (pq _ hin) hstep ih

theorem alone_append {c : C} {env : Env} {y : StrandId} {p : Machine P → Prop} {a b d : Machine P}
    (ab : StepsAlone c env y p a b) (bd : StepsAlone c env y p b d) : StepsAlone c env y p a d := by
  induction ab with
  | refl => exact bd
  | step _ _ _ hin hstep _ ih => exact .step _ _ _ hin hstep (ih bd)

end

/-! ## The example -/

def prog : Script := JoinHandle.script
def takeEnv : Env := takeAll
def views : Sites := JoinHandle.sites
def judges : Judges Path' := pathJudges
def caseViews : Views Path' := views.view
def casePlaces : Denotes Path' := views.denotes
def anyValue : Place → Owned → Prop := fun _ _ => True

/-- The starter, its outer sibling and its one child. -/
def starterId : StrandId := [0]
def siblingId : StrandId := [1]
def childId : StrandId := [0, 0]

/-- The schedules: before the outer launch, the outer launch, the inner
launch, the sibling's two steps that end its reference to `b`, the child's
steps to the ready join, and the committed join. -/
def bornS : List StrandId := [[], []]
def outerS : List StrandId := bornS ++ [[]]
def innerS : List StrandId := outerS ++ [starterId]
def relBeforeS : List StrandId := innerS ++ [siblingId]
def releaseS : List StrandId := relBeforeS ++ [siblingId]
def readyS : List StrandId := releaseS ++ List.replicate 5 childId
def joinedS : List StrandId := readyS ++ [starterId]

#guard outerS == JoinHandle.outer && innerS == JoinHandle.inner && readyS == JoinHandle.beforeJoin true

/-- The machine after a schedule; only schedules the inputs allow are used. -/
def mach (sched : List StrandId) : Machine Pt := (afterSteps prog takeEnv sched).getD {}

theorem mach_eq {sched : List StrandId} (h : (afterSteps prog takeEnv sched).isSome = true) :
    afterSteps prog takeEnv sched = some (mach sched) := by
  unfold mach
  cases e : afterSteps prog takeEnv sched with
  | none => rw [e] at h; cases h
  | some x => rfl

theorem reaches_mach {sched : List StrandId} (h : (afterSteps prog takeEnv sched).isSome = true) :
    Reaches prog takeEnv (Machine.start prog) (mach sched) :=
  foldl_reaches sched (mach_eq h)

theorem step_mach {sched : List StrandId} {s : StrandId}
    (h₁ : (afterSteps prog takeEnv sched).isSome = true)
    (h₂ : (afterSteps prog takeEnv (sched ++ [s])).isSome = true) :
    stepBy prog takeEnv (mach sched) s = some (mach (sched ++ [s])) := by
  have e₁ := mach_eq h₁
  have e₂ := mach_eq h₂
  unfold afterSteps at e₁ e₂
  rw [List.foldl_append, e₁] at e₂
  simpa only [List.foldl_cons, List.foldl_nil, Option.bind] using e₂

theorem reaches_between {s₁ s₂ : List StrandId} (h₁ : (afterSteps prog takeEnv s₁).isSome = true)
    (h₂ : (afterSteps prog takeEnv (s₁ ++ s₂)).isSome = true) :
    Reaches prog takeEnv (mach s₁) (mach (s₁ ++ s₂)) := by
  have e₁ := mach_eq h₁
  have e₂ := mach_eq h₂
  unfold afterSteps at e₁ e₂
  rw [List.foldl_append, e₁] at e₂
  exact foldl_reaches s₂ e₂

theorem some_born : (afterSteps prog takeEnv bornS).isSome = true := by decide +kernel
theorem some_outer : (afterSteps prog takeEnv outerS).isSome = true := by decide +kernel
theorem some_inner : (afterSteps prog takeEnv innerS).isSome = true := by decide +kernel
theorem some_relBefore : (afterSteps prog takeEnv relBeforeS).isSome = true := by decide +kernel
theorem some_release : (afterSteps prog takeEnv releaseS).isSome = true := by decide +kernel
theorem some_ready : (afterSteps prog takeEnv readyS).isSome = true := by decide +kernel
theorem some_joined : (afterSteps prog takeEnv joinedS).isSome = true := by decide +kernel

/-- The committed join's trace and the outer launch's length. -/
def joinTrace : List Event := (mach joinedS).trace.toList
def launchSize : Nat := (mach outerS).trace.size

/-! ## The test at each machine -/

def noAtomic (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match st.mode with
    | .atomic .. => false
    | _ => true

/-- `MemberResources` of every strand, decided at a machine whose pending
releases walk the value's handles. -/
def resourcesAt (m : Machine Pt) : Bool :=
  (m.store.roots.all fun h => h.2.handleList.all fun o => (m.obj? o).any Obj.live) &&
  m.strands.all fun st =>
    match st.pending with
    | .release p walk :: _ =>
      (match m.store.get? p with
       | some (.owned v) => walk v == v.handles
       | _ => true) &&
      m.objects.all fun (o, ob) =>
        ob.live || p.root != ob.kind.root o || (m.store.root? p.root).isSome
    | .endOfLife o r :: _ =>
      r.isNone && (m.obj? o).any fun ob =>
        ob.live && ob.handles == 0 && (m.walk? o).isSome && (m.store.root? (ob.kind.root o)).isSome
    | _ => true

/-- What a member's run alone needs at each of its machines, its stored
handles live and counted among them. -/
def soloNode (y : StrandId) (m : Machine Pt) : Bool :=
  !stuckB prog takeEnv.solo m y && copyNamesAt prog m && coveredInB views m && readsNoInput prog m &&
    ((m.strand? y).all fun st => soloLocations prog takeEnv.solo m st) && handlesCountedAt m &&
    Replay.storedLive m

def soloFuel : Nat := 12

/-- Each member a strand's step starts runs alone within the fuel. -/
def launchesChecked (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match stepBy prog takeEnv m st.id with
    | none => true
    | some m' => m'.members.all fun x =>
        m.members.contains x || soloWalk prog takeEnv.solo x.1 (soloNode x.1) soloFuel m'

/-- From the outer launch on, a step outside the starter that stays on the
committed join's trace keeps the frozen object's root. -/
def frozenKept (m : Machine Pt) : Bool :=
  decide (m.trace.size < launchSize) ||
    (stepSources m).all fun src =>
      match stepAt prog takeEnv m src with
      | none => true
      | some m' => !m'.trace.toList.isPrefixOf joinTrace || starterId.isPrefixOf (m.originOf src.concerns) ||
          m.store.root? objectValue.root == m'.store.root? objectValue.root

def walkTest (m : Machine Pt) : Bool :=
  sitesAtChoice takeEnv judges views prog m && rowsStayLocalAt prog takeEnv m && handlesCountedAt m &&
    noCellsAt prog m && copyNamesAt prog m && readsNoInput prog m && noAtomic m &&
    resourcesAt m && launchesChecked m && frozenKept m

def pathFuel : Nat := 24

-- Each part of the test separately, so that a failing part is named.
#guard prefixWalk prog takeEnv (sitesAtChoice takeEnv judges views prog) joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv (rowsStayLocalAt prog takeEnv) joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv handlesCountedAt joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv (noCellsAt prog) joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv (copyNamesAt prog) joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv (readsNoInput prog) joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv noAtomic joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv resourcesAt joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv launchesChecked joinTrace pathFuel (Machine.start prog)
#guard prefixWalk prog takeEnv frozenKept joinTrace pathFuel (Machine.start prog)

theorem walked : prefixWalk prog takeEnv walkTest joinTrace pathFuel (Machine.start prog) = true := by
  decide +kernel

theorem node_parts {m : Machine Pt} (h : walkTest m = true) :
    sitesAtChoice takeEnv judges views prog m = true ∧ rowsStayLocalAt prog takeEnv m = true ∧
    handlesCountedAt m = true ∧ noCellsAt prog m = true ∧ copyNamesAt prog m = true ∧
    readsNoInput prog m = true ∧ noAtomic m = true ∧ resourcesAt m = true ∧
    launchesChecked m = true ∧ frozenKept m = true := by
  simp only [walkTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩, k⟩ := h
  exact ⟨a, b, c, d, e, f, g, i, j, k⟩

theorem soloNode_parts {y : StrandId} {m : Machine Pt} (h : soloNode y m = true) :
    stuckB prog takeEnv.solo m y = false ∧ copyNamesAt prog m = true ∧ coveredInB views m = true ∧
    readsNoInput prog m = true ∧
    (m.strand? y).all (fun st => soloLocations prog takeEnv.solo m st) = true ∧
    handlesCountedAt m = true ∧ Replay.storedLive m = true := by
  simp only [soloNode, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨a, b, c, d, e, f, g⟩

/-! ## Every machine on a path to the ready join -/

theorem ready_reached : Reaches prog takeEnv (Machine.start prog) (mach readyS) :=
  reaches_mach some_ready

theorem ready_step : stepBy prog takeEnv (mach readyS) starterId = some (mach joinedS) :=
  step_mach (sched := readyS) (s := starterId) some_ready some_joined

theorem joined_reached : Reaches prog takeEnv (Machine.start prog) (mach joinedS) :=
  ready_reached.tail (s := .strand starterId) ready_step

theorem ready_prefix : (mach readyS).trace.toList <+: joinTrace :=
  prefix_of_reaches ready_reached (.step _ _ _ (.strand starterId) ready_step (.refl _))

theorem node_of {m₀ : Machine Pt} (reached : Reaches prog takeEnv (Machine.start prog) m₀)
    (pre : m₀.trace.toList <+: joinTrace) : walkTest m₀ = true :=
  prefixWalk_reaches reached walked (.refl _) pre

theorem passes {m₀ : Machine Pt} (h : PassesThrough prog takeEnv (mach readyS) m₀) : walkTest m₀ = true :=
  node_of h.1 ((prefix_of_reaches h.1 h.2).trans ready_prefix)

/-! ## The premises of `MemberFacts` at the ready join -/

theorem den_b {o : StrandId} {n k : Nat} {r : Path'} {z : Place} (h : casePlaces o n k r z) :
    r = ["b"] := by
  change (if r == ["b"] then some JoinHandle.other else none) = some z at h
  split at h
  · exact eq_of_beq ‹_›
  · cases h

theorem separation : SeparationSound judges caseViews casePlaces := by
  intro o n k k' p q x y _ hp hq proved
  rw [den_b hp, den_b hq] at proved
  rcases proved with sep | ⟨l, _, _, cert, _, _⟩
  · have e : judges.separate ["b"] ["b"] = .notProved := rfl
    rw [e] at sep
    cases sep
  · change (if o.isEmpty then _ else _) = SiteView.certified l at cert
    split at cert <;> cases cert

theorem permitted : PermittedChoice judges caseViews takeEnv := by
  intro o n _
  rcases o with _ | ⟨x, xs⟩
  · change (caseViews [] 0).permits judges = true
    decide +kernel
  · change (caseViews [0] 0).permits judges = true
    decide +kernel

/-- Whether a control starts a context. -/
def startsAt : Control Pt → Bool
  | .start .. => true
  | _ => false

/-- A row that never ends with a start, whatever its reads give. -/
def NoStart : Row Pt → Prop
  | .read _ k => ∀ h, NoStart (k h)
  | .consume _ k _ => ∀ h, NoStart (k h)
  | .write _ _ next => NoStart next
  | .claim _ _ k => ∀ h, NoStart (k h)
  | .outside _ => True
  | .finish ctl => startsAt ctl = false

theorem execRow_noStart {r : StrandReach} (row : Row Pt) :
    ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent} {ctl : Control Pt},
      NoStart row → execRow r row s acc = .ok s' evs ctl → startsAt ctl = false := by
  induction row with
  | read p k ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · exact ih _ (no _)
    · intro h; cases h
  | consume p k mark ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · exact ih _ (no _)
    · intro h; cases h
  | write p v next ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · exact ih no
    · intro h; cases h
  | claim p update k ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · split
      · exact ih _ (no _)
      · split
        · exact ih _ (no _)
        · intro h; cases h
    · intro h; cases h
  | outside why =>
    intro s acc s' evs ctl _ h
    simp [execRow] at h
  | finish c =>
    intro s acc s' evs ctl no h
    simp only [execRow, RowResult.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact no

theorem rows_noStart (pt : Pt) (act : ActId) : NoStart (Code.rowAt prog pt act) := by
  obtain ⟨i, j⟩ := pt
  show NoStart (Script.rowOf JoinHandle.script (i, j) act)
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
  all_goals first
    | exact rfl
    | trivial
    | (intro h
       rcases h with ⟨_ | _ | _ | _ | _⟩ | _ | _
       all_goals first | exact rfl | trivial)

theorem rows_noTail (pt : Pt) (act : ActId) : Row.NoTail (Code.rowAt prog pt act) := by
  obtain ⟨i, j⟩ := pt
  show Row.NoTail (Script.rowOf JoinHandle.script (i, j) act)
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
  all_goals first
    | exact rfl
    | trivial
    | (intro h
       rcases h with ⟨_ | _ | _ | _ | _⟩ | _ | _
       all_goals first | exact rfl | trivial)

theorem startValues : StartArgsAreValues prog := by
  intro pt act r s s' accs entry args dest next walk h
  have := execRow_noStart (r := r) (Code.rowAt prog pt act) (rows_noStart pt act) h
  cases this

theorem sitesHold : SitesFaithfulIn prog judges caseViews casePlaces takeEnv (mach readyS) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m₀ st f callers s' accs members cells next pass hst hmode hpend hf hrow
    have hs := (node_parts (passes pass)).1
    unfold sitesAtChoice at hs
    simp only [Bool.and_eq_true] at hs
    exact siteChecks_site hs.1 hst hmode hpend hf hrow
  · intro m₀ st f callers s' accs ctl y k pass hst hmode hpend hf hrow hwait hmem hpre
    have hs := (node_parts (passes pass)).1
    unfold sitesAtChoice at hs
    simp only [Bool.and_eq_true] at hs
    exact siteChecks_waits hs.1 hst hmode hpend hf hrow hwait hmem hpre
  · intro n pass
    have hs := (node_parts (passes pass)).1
    unfold sitesAtChoice at hs
    simp only [Bool.and_eq_true] at hs
    exact hs.2

theorem stayLocal : RowsStayLocalIn prog takeEnv (mach readyS) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m₀ st f callers s' evs ctl took hst hmode hp hf hrow
    obtain ⟨reach, m₁, step, rest⟩ := took
    have parts := node_parts (passes ⟨reach, .step _ _ _ (.strand st.id) step rest⟩)
    have hsrc := rowsStayLocalAt_row parts.2.1 hst hmode hp hf hrow (by simp [step])
    exact rowSources_of_rowSourcesB hsrc
      (PremisesWalked.readsInputs_ctl parts.2.2.2.2.2.1 hst hf hrow)
  · intro m₀ m₁ st k dest writes next reach hstep rest hst hmode
    have parts := node_parts (passes ⟨reach, .step _ _ _ (.host st.id) hstep rest⟩)
    have h1 := List.all_eq_true.mp parts.2.2.2.2.2.1 st (mem_of_strand? hst)
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next p took hst hmode _ _ _
    obtain ⟨reach, m₁, step, rest⟩ := took
    have parts := node_parts (passes ⟨reach, .step _ _ _ (.strand st.id) step rest⟩)
    have h1 := List.all_eq_true.mp parts.2.2.2.2.2.2.1 st hst
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next b reads pass hst hmode _ _ _
    have h1 := List.all_eq_true.mp (node_parts (passes pass)).2.2.2.2.2.2.1 st hst
    simp [hmode] at h1

theorem resources_of {m : Machine Pt} (h : resourcesAt m = true) {st : Strand Pt}
    (mem : st ∈ m.strands) : MemberResources m st := by
  simp only [resourcesAt, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨live, each⟩ := h
  refine ⟨?_, ?_⟩
  · intro x hx o ho
    have found := live x hx o ho
    cases e : m.obj? o with
    | none => rw [e] at found; cases found
    | some ob => rw [e] at found; exact ⟨ob, rfl, found⟩
  · have hs := each st mem
    revert hs
    cases hp : st.pending with
    | nil => intro _; trivial
    | cons x rest =>
      cases x with
      | release p walk =>
        intro hs
        simp only [Bool.and_eq_true, List.all_eq_true] at hs
        obtain ⟨hv, hobj⟩ := hs
        refine ⟨fun w hw => ?_, fun o ob ho dead root => ?_⟩
        · simp only [hw, beq_iff_eq] at hv
          exact (congrArg (fun l => List.Perm l w.handles) hv).mpr (List.Perm.refl _)
        · unfold Machine.obj? at ho
          obtain ⟨⟨q, x⟩, found, rfl⟩ := Option.map_eq_some_iff.mp ho
          have id : q = o := by simpa using List.find?_some found
          have hm : (x.live || p.root != x.kind.root q || (m.store.root? p.root).isSome) = true :=
            hobj (q, x) (List.mem_of_find?_eq_some found)
          change x.live = false at dead
          change p.root = x.kind.root o at root
          rw [← id] at root
          intro e
          rw [dead, ← root, bne_self_eq_false, e] at hm
          simp at hm
      | endOfLife o r =>
        intro hs
        simp only [Bool.and_eq_true] at hs
        obtain ⟨hr, hob⟩ := hs
        refine ⟨Option.isNone_iff_eq_none.mp hr, ?_⟩
        cases e : m.obj? o with
        | none => rw [e] at hob; cases hob
        | some ob =>
          rw [e] at hob
          simp only [Option.any, Bool.and_eq_true, beq_iff_eq] at hob
          obtain ⟨⟨⟨hl, hh⟩, hw⟩, hroot⟩ := hob
          cases ew : m.walk? o with
          | none => rw [ew] at hw; cases hw
          | some walk =>
            refine ⟨ob, walk, rfl, hl, hh, rfl, ?_⟩
            intro en
            rw [en] at hroot
            cases hroot
      | drop _ => intro _; trivial

/-- A step that starts a member: that member runs alone as the walk tested. -/
theorem launch_solo {m m' : Machine Pt} {s y : StrandId} {k : MemberKey}
    (h : launchesChecked m = true) (step : stepBy prog takeEnv m s = some m')
    (mem : (y, k) ∈ m'.members) (fresh : (y, k) ∉ m.members) :
    soloWalk prog takeEnv.solo y (soloNode y) soloFuel m' = true := by
  obtain ⟨st, hst, rfl⟩ := strand_of_stepBy step
  have h1 := List.all_eq_true.mp h st hst
  simp only [step] at h1
  have h2 := List.all_eq_true.mp h1 (y, k) mem
  simp only [Bool.or_eq_true] at h2
  rcases h2 with known | solo
  · exact absurd (by simpa using known) fresh
  · exact solo

theorem obligations : ObligationsSound prog judges caseViews casePlaces takeEnv (mach readyS) := by
  intro y k start hstart _ n hn
  obtain ⟨before, s, hbefore, hstep, hrest, hfresh, hmem, _⟩ := hstart
  have parts := node_parts (passes ⟨hbefore, .step _ _ _ (.strand s) hstep hrest⟩)
  have solo := launch_solo parts.2.2.2.2.2.2.2.2.1 hstep hmem hfresh
  have hnode := soloWalk_alone hn solo
  obtain ⟨hstuck, hnames, hcov, hinput, hrow, _, _⟩ := soloNode_parts hnode
  refine ⟨not_stuck_of_stuckB hstuck, ?_, copyNamesApart_of_copyNamesAt hnames y, ?_⟩
  · cases hs : n.strand? y with
    | none =>
      intro st f fs store evs ctl hst
      rw [hs] at hst
      cases hst
    | some st =>
      have hid : st.id = y := id_of_strand? hs
      have hloc : soloLocations prog takeEnv.solo n st = true := by
        rw [hs] at hrow
        simpa [Option.all] using hrow
      have hin : rowReadsInputs prog n st = false := by
        have h1 := List.all_eq_true.mp hinput st (mem_of_strand? hs)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact h1.2
      have row := soloRow_of_soloLocations (env := takeEnv) hloc
        (copyNamesApart_of_copyNamesAt hnames st.id) (hid.symm ▸ hs) hin
      rw [hid] at row
      exact row
  · intro i e a hi hpre hkind hrel z k' hmem' htaken hz
    exact coveredIn_of_coveredInB hcov i e a z k' hi hkind hrel hmem' htaken (prefix_trans hz hpre)

/-- Each machine of a member's run alone from its launch, as the walk
tested it, keeps its stored handles live and counted. -/
theorem soloRunsCounted (y : StrandId) (k : MemberKey) (start : Machine Pt)
    (hstart : MemberStart prog takeEnv (mach readyS) y k start) (n : Machine Pt)
    (hn : StepsAlone prog takeEnv.solo y (fun _ => True) start n) :
    StoredHandlesLive n ∧ HandlesCountedIn n := by
  obtain ⟨before, s, hbefore, hstep, hrest, hfresh, hmem, _⟩ := hstart
  have parts := node_parts (passes ⟨hbefore, .step _ _ _ (.strand s) hstep hrest⟩)
  have solo := launch_solo parts.2.2.2.2.2.2.2.2.1 hstep hmem hfresh
  obtain ⟨_, _, _, _, _, hcount, hlive⟩ := soloNode_parts (soloWalk_alone hn solo)
  exact ⟨(Replay.storedLive_iff n).mp hlive, handlesCounted_of_handlesCountedAt hcount⟩

theorem siteFacts (b : MemberSite Pt) (hocc : b.Occurs prog takeEnv (mach readyS)) :
    b.Targets caseViews casePlaces anyValue ∧ b.Contributions prog takeEnv anyValue := by
  obtain ⟨hreach, hpresent, hrun, hpend, ⟨fs, hframes⟩, ⟨evs, hrow⟩, _, hstep, hrest⟩ := hocc
  have parts := node_parts (passes ⟨hreach, .step _ _ _ (.strand b.starter.id) hstep hrest⟩)
  have hnil : b.cells = [] :=
    cells_nil_of_noCellsAt parts.2.2.2.1 (mem_of_strand? hpresent) hrun hpend hframes hrow
  refine ⟨?_, ?_⟩
  · unfold MemberSite.Targets
    rw [hnil]
    exact ⟨List.Pairwise.nil, fun cl hcl => by cases hcl⟩
  · intro y k hmem hfresh
    have solo := launch_solo parts.2.2.2.2.2.2.2.2.1 hstep hmem hfresh
    have hcopy : ∀ s, b.CopyStarts anyValue y s → s = b.start.store := by
      intro s hs
      unfold MemberSite.CopyStarts at hs
      rw [hnil] at hs
      rcases hs.1 with h | ⟨_, h⟩
      · exact h
      · exact h.trans rfl
    refine ⟨fun i cl hcl => by simp [hnil] at hcl, ?_, ?_⟩
    · unfold MemberSite.CopyStarts
      rw [hnil]
      exact ⟨Or.inl rfl, fun i cl hcl => by simp at hcl⟩
    · intro s t hs ht u hu
      have es := hcopy s hs
      have et := hcopy t ht
      subst es et
      have hu' : StepsAlone prog takeEnv.solo y (fun _ => True) b.start u := hu
      have hnode := soloWalk_alone hu' solo
      refine ⟨copyNamesApart_of_copyNamesAt (soloNode_parts hnode).2.1 y, u, hu, rfl, rfl, rfl,
        rfl, rfl, fun _ _ => rfl, fun _ _ _ _ i cl hcl => by simp [hnil] at hcl,
        fun _ _ _ i cl hcl => by simp [hnil] at hcl⟩

theorem readyFacts : MemberFacts prog takeEnv judges caseViews casePlaces anyValue (mach readyS) where
  separation := separation
  obligations := obligations
  permitted := permitted
  values := startValues
  inexhaustible := fun _ _ => rfl
  reached := ready_reached
  faithful :=
    ⟨coveredIn_of_coveredInB (S := views) (by decide +kernel), sitesHold, stayLocal,
      fun _ pass => handlesCounted_of_handlesCountedAt (node_parts (passes pass)).2.2.1,
      FirstFrameTailsIn.of_noTail rows_noTail, by
        intro n y took
        obtain ⟨reach, m₁, step, rest⟩ := took
        exact copyNamesApart_of_copyNamesAt
          (node_parts (passes ⟨reach, .step _ _ _ (.strand y) step rest⟩)).2.2.2.2.1 y⟩
  lawful := by
    intro m₀ st f callers s' accs members cells next cl pass hst hmode hpend hf hrow hcl
    rw [cells_nil_of_noCellsAt (node_parts (passes pass)).2.2.2.1 hst hmode hpend hf hrow] at hcl
    cases hcl
  sites := siteFacts
  resources := fun _ pass _ hst _ => resources_of (node_parts (passes pass)).2.2.2.2.2.2.2.1 hst
  soloHandles := soloRunsCounted

#print axioms walked
#print axioms readyFacts

end Probe.JoinHandleProof
