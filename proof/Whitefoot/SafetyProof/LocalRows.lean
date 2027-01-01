module

public import Whitefoot.SafetyProof.FittingRows
public import Whitefoot.SafetyProof.WaitingOutside
public import Whitefoot.SafetyProof.BodyLoans
public import Whitefoot.ConcurrencyProof.CopiesUnnamed
public import Whitefoot.CallProof.StateReach

/-!
# Each step before the first taken permission names only its own places [PAR-1]

The places a step names are bounded by what its machine holds
(`FittingRows.supplied`), and what the machine holds is bounded by the steps
before it (`MemberStacks.copiesAndTargets`, `TamePlaces.rowsClear`). So the two
are proved together, by induction on the execution (`local_before`): at each
strict predecessor of the endpoint the earlier steps already stay local, which
bounds its own row. No predecessor has taken a permission; the endpoint may
just have taken the first one. A guard's test is looked at also where no step
follows, so for it the machine the last step leaves is needed too (`arrived`).

`Supplies` states what the sources alone do not give: the values the host and
the input deliver, where references are bound, what a route keeps, and how a
reference read in another activation's variable is held (`OuterReads`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.LocalRows

open RowPlaces FittingRows ReadyArrivalsProof FrozenBorrow PrefixInduction
open DescribeProof.MemberStacks (copiesAndTargets located)

variable {c : Started SiteCode} {env : Env} {z u v : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt}
  {evs : List RowEvent} {ctl : Control SourcePt} {σ : StateSetting} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {ty : SourceTyping}

/-! ## What is assumed -/

/-- What an accepted source and the values it starts with give. -/
structure Program (c : Started SiteCode) (ty : SourceTyping) (sp : SourceStateParams σ)
    (bound : List (String × Owned)) : Prop where
  inputs : CalleeRows.Inputs c ty
  reads : StateReading c.code.base.source c.code.base.params sp bound
  releases : RowReaches.ReleasesNamed c.code.base.params
  names : SourceNames.Fns c.code.base.source
  stays : MembersStayInRegion c.code
  entry : (Code.entryStart (P := SourcePt) c).Formed
  tame : CallProof.TamePlaces.HoldsTame (Machine.start c : Machine SourcePt)

/-- No reference is taken from a variable of another activation. -/
def NoneOutside (u : Machine SourcePt) (f : Frame SourcePt) (took : Place → Prop) : Prop :=
  ∀ a n h, took ⟨.binding a n, []⟩ → a ≠ f.act → u.store.root? (.binding a n) = some h → h.places = []

/-- **The premise on references read in another activation's variables.** A
member that takes a reference from a variable declared outside it has the same
reference in its own binding of that name. Outside members no step takes a
reference from another activation's variable, because no reference leads to a
variable that stores one. Both rest on one fact of typing, that `isReference`
tells each variable that stores a reference, so that a launch gives the member
the variable's value and a borrow of such a variable is none of a value. The
first also rests on the order of the members: once the member is launched no
earlier sibling binds the variable again. -/
structure OuterReads (c : Started SiteCode) (env : Env) (z : Machine SourcePt) : Prop where
  member : ∀ u st f evs ctl, RowTaken c env z u st f evs ctl → f.point.caller ≠ none → OuterAlike u f (TakenAt f evs)
  plain : ∀ u st f evs ctl, RowTaken c env z u st f evs ctl → f.point.caller = none →
    NoneOutside u f (RowReaches.Took evs)
  test : ∀ (u : Machine SourcePt) (st : Strand SourcePt) (f : Frame SourcePt) callers o (h : Atomic)
    (seen : List (Held × Nat)) next b reads, PassesThrough c env z u → st ∈ u.strands →
    st.mode = .atomic o h seen next → st.frames = f :: callers → seen.length = h.words.length →
    evalTest (h.held o) (h.test (seen.map (·.1))) u.store [] = .ok (b, reads) → NoneOutside u f (ReadIn reads)

/-- What each step to `z` is supplied with beside its places: the values
delivered to it, that it binds references in a binding and, in another
activation's, only to places of that activation, that a constant holds no
handle, that the objects an atomic statement begins on are live and shared, and
the routes of the frozen objects it reads in through a reference. The routes may
be shown from the steps before and from the places the step itself names being
local. -/
structure Supplies (c : Started SiteCode) (env : Env) (z : Machine SourcePt) : Prop where
  delivered : CopiesUnnamed.Deliveries c env z
  handed : ∀ u st f evs ctl, RowTaken c env z u st f evs ctl → ∀ r ts b, RowEvent.refBind r ts b ∈ evs →
    ∃ a n, r = .binding a n ∧ (a = f.act ∨ ∀ q ∈ ts ++ b.places, localB [u.store] a [] q = true)
  constants : ∀ u st f evs ctl, RowTaken c env z u st f evs ctl → ∀ n p o, p.root = .constant n →
    u.store.get? p = some (.owned (.handle o)) → False
  shared : ∀ u st f evs o h next, RowTaken c env z u st f evs (.atomicBegin o h next) → ∀ i ∈ h.held o,
    (∃ p, u.store.get? p = some (.owned (.handle i))) → u.liveRoot i (.state i) = true
  rowRoutes : ∀ u st f evs ctl, RowTaken c env z u st f evs ctl → RowsStayLocalIn c env u →
    (∀ a ∈ RowEvent.accesses evs, LocalTo [u.store] f.act [] a.place) →
    RoutesKept u st.id (RowReaches.Took evs) (RowEvent.accesses evs)
  testRoutes : ∀ u st f reads, TestTaken c env z u st f reads → RowsStayLocalIn c env u →
    (∀ a ∈ reads, LocalTo [u.store] f.act [] a.place) → RoutesKept u st.id (ReadIn reads) reads
  outer : OuterReads c env z

/-! ## Endpoints on the way -/

theorem taken_later (row : RowTaken c env v u st f evs ctl) (way : Reaches c env v z) :
    RowTaken c env z u st f evs ctl :=
  let ⟨reach, n, step, rest⟩ := row.taken
  { row with taken := ⟨reach, n, step, rest.trans way⟩ }

theorem Supplies.earlier (s : Supplies c env z) (way : Reaches c env v z) : Supplies c env v where
  delivered := ⟨fun u st f callers store evs ctl ⟨reach, n, step, rest⟩ =>
      s.delivered.immediate u st f callers store evs ctl ⟨reach, n, step, rest.trans way⟩,
    fun u n st k dest writes next reach step rest =>
      s.delivered.waiting u n st k dest writes next reach step (rest.trans way)⟩
  handed u st f evs ctl row := s.handed u st f evs ctl (taken_later row way)
  constants u st f evs ctl row := s.constants u st f evs ctl (taken_later row way)
  shared u st f evs o h next row := s.shared u st f evs o h next (taken_later row way)
  rowRoutes u st f evs ctl row := s.rowRoutes u st f evs ctl (taken_later row way)
  testRoutes u st f reads test :=
    let ⟨reach, n, step, rest⟩ := test.taken
    s.testRoutes u st f reads { test with taken := ⟨reach, n, step, rest.trans way⟩ }
  outer :=
    ⟨fun u st f evs ctl row => s.outer.member u st f evs ctl (taken_later row way),
      fun u st f evs ctl row => s.outer.plain u st f evs ctl (taken_later row way),
      fun u st f callers o h seen next b reads on =>
        s.outer.test u st f callers o h seen next b reads ⟨on.1, on.2.trans way⟩⟩

theorem alike_of_none {took : Place → Prop} (none_ : NoneOutside u f took) : OuterAlike u f took :=
  fun a n h taken other found some_ => absurd (none_ a n h taken other found) some_

/-! ## A row -/

/-- A launch row reads and writes nothing: the references it passes on were read
by the row before. -/
theorem launch_quiet {c : SiteCode} {pt : SourcePt} {act : ActId} {r : StrandReach} {s t : Store} {evs : List RowEvent}
    {ctl : Control SourcePt} (ran : execRow r (c.rowAt pt act) s [] = .ok t evs ctl) {e : String × Held}
    (mem : e ∈ pt.refs) : RowEvent.accesses evs = [] := by
  unfold SourcePt.refs at mem
  split at mem
  · rename_i range refs inside role
    cases site : c.siteAt pt with
    | none =>
      simp only [SiteCode.rowAt, site, role, sourceRowOf, sourceRowWith, execRow] at ran
      cases ran
    | some s =>
      have ready : ∀ g, s.ready g pt = true := fun g => by simp only [SourceSite.ready, role]
      simp only [SiteCode.rowAt, site, siteRow, ready, ite_true] at ran
      repeat' split at ran
      all_goals first
        | (simp only [execRow, RowResult.ok.injEq] at ran
           rw [← ran.2.1]
           rfl)
        | (simp only [execRow] at ran
           cases ran)
        | cases ran
  · cases mem

private theorem refs_plain (plain : f.point.caller = none) : f.point.refs = [] := by
  unfold SourcePt.refs
  rw [plain]

/-- Each strict predecessor of a machine on the way has the steps to it local. -/
def Past (c : Started SiteCode) (env : Env) (m : Machine SourcePt) : Prop :=
  Before c env (fun u => NoneTaken u ∧ RowsStayLocalIn c env u) m

section Step

variable {ms : Nat → Machine SourcePt} {t : Nat}

/-- What an earlier step was given, where the later steps stay local. -/
theorem given_before (P : Program c ty sp bound) (run : RunTo c env ms t) (none_ : NoneTaken (ms t))
    (rows : RowsStayLocalIn c env (ms t)) : ∀ j, j < t → ∀ src, stepAt c env (ms j) src = some (ms (j + 1)) →
      ∀ x, (ms j).strand? src.concerns = some x → FrameReach.Given c env (ms j) x src := by
  intro j less src step x look
  have reach := run.started (Nat.le_of_lt less)
  have way := run.reaches (Nat.le_of_lt less) (Nat.le_refl t)
  have here : RunTo c env ms j := ⟨run.1, fun i lt => run.2 i (Nat.lt_trans lt less)⟩
  have targets := (copiesAndTargets P.inputs.accepts P.inputs.formed P.inputs.texts P.inputs.once P.entry
    (MemberRestriction.localRows way rows) here (none_.before reach way) (running_of_stepAt step)).2
  exact DescribeProof.MemberStacks.supplied rows targets.refs reach step (run.reaches less (Nat.le_refl t)) x look

/-- The references held before the first overlap lead to no word and to no
private reference of a member. -/
theorem tame_before (P : Program c ty sp bound) (run : RunTo c env ms t) (none_ : NoneTaken (ms t))
    (rows : RowsStayLocalIn c env (ms t)) : ∀ j, j ≤ t → CallProof.TamePlaces.HoldsTame (ms j) :=
  CallProof.TamePlaces.tameHeld P.inputs P.reads P.releases P.names run none_ (given_before P run none_ rows) P.tame

/-- **A row of a step before the first taken permission meets the locality
premise, where the steps before it do.** -/
theorem row_local (P : Program c ty sp bound) (run : RunTo c env ms t) (none_ : NoneTaken (ms t))
    (rows : RowsStayLocalIn c env (ms t)) (s : Supplies c env z) (row : RowTaken c env z (ms t) st f evs ctl) :
    RowSources env (ms t) st f evs ctl := by
  obtain ⟨reach, n, step, rest⟩ := row.taken
  have move : stepAt c env (ms t) (.strand st.id) = some n := step
  have live := running_of_stepAt move
  have look := strand?_of_nodup (strandIds_nodup reach) row.mem
  obtain ⟨callers, frames⟩ := row.frames
  have active : RunningFrame c env (ms t) st.id st f := ⟨reach, live, look, row.idle, row.running, callers, frames⟩
  have top : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have settle := siteCode_rowsSettle (c := c) P.inputs.accepts P.inputs.formed
    (sitesFollow_of_formed P.inputs.formed) P.inputs.texts P.inputs.once
  have good : c.code.Good f.point := (SourceStops.settled settle reach st row.mem).1 f top
  obtain ⟨copies, targets⟩ := copiesAndTargets P.inputs.accepts P.inputs.formed P.inputs.texts P.inputs.once P.entry
    rows run none_ live
  have tame := tame_before P run none_ rows
  have clear := CallProof.TamePlaces.rowsClear P.inputs P.reads P.releases P.names run none_ tame
  have unplaced : ∀ g ∈ c.code.base.source.fns, FnNamesOf CallProof.InputOperands.Unplaced g := fun _ hg =>
    CallProof.InputOperands.reads_unplaced P.reads hg
  have outer : OuterAlike (ms t) f (TakenAt f evs) := by
    by_cases plain : f.point.caller = none
    · refine alike_of_none fun a n h taken => ?_
      rcases taken with taken | ⟨e, he, _⟩
      · exact s.outer.plain _ _ _ _ _ row plain a n h taken
      · rw [refs_plain plain] at he
        cases he
    · exact s.outer.member _ _ _ _ _ row plain
  have grounds : Grounds (ms t) f (Home f) (TakenAt f evs) := by
    refine ⟨targets.refs.plain, fun n h found q hq k root => ?_,
      fun r h found q hq => (tame t (Nat.le_refl t) r h found q hq).noWord, outer⟩
    unfold Home homeIn
    cases inside : f.point.inside with
    | none => rfl
    | some w =>
      exact targets.fixed.held row.mem row.running top inside _ h found k
        (by rw [← root]; exact DescribeProof.MemberStacks.placeNamed hq)
  have holds : FittingRows.Holds c.code (ms t) f (TakenAt f evs) := {
    outer := fun w inside x d mem => CallProof.InputLinks.outer_slot P.inputs run clear active unplaced inside mem
    call := fun a role first g pi fn info x listed =>
      CallProof.InputLinks.call_slot P.inputs run clear active unplaced
        (by simp only [SourcePt.callAct?, role]) first fn info listed
    saved := (copies st row.mem).saved row.running frames
    taken := fun e he => .inr ⟨e, he, rfl⟩
    grounds := grounds }
  have names := supplied P.reads P.inputs.formed good
    (fun w inside => placed P.inputs P.stays run active inside) holds
  obtain ⟨store, ran⟩ := row.ran
  have straight := (located P.inputs.accepts P.inputs.formed P.inputs.texts P.inputs.once reach none_).straight st row.mem
  refine row_sources (from_ := TakenAt f evs) (fun p took => .inl took) straight
    (RowReaches.rowAt_reach P.reads (RowReaches.run_stands P.inputs.formed) P.releases P.names names) grounds ran ?_
    (s.delivered.immediate _ _ _ callers store _ _ row.taken row.mem row.running row.idle frames ran)
    (s.handed _ _ _ _ _ row) (s.constants _ _ _ _ _ row)
    (fun o h next is => s.shared _ _ _ evs o h next (is ▸ row))
  intro near r h q a o taken found hq ha cov root
  rcases taken with took | ⟨e, he, _⟩
  · exact s.rowRoutes _ _ _ _ _ row rows near r h q a o took found hq ha cov root
  · rw [launch_quiet (c := c.code) ran he] at ha
    cases ha

/-- What a guard's test needs of the machine it reads, which the last step has
left: here the step need not be followed by another. -/
structure Arrived (c : Started SiteCode) (env : Env) (m : Machine SourcePt) : Prop where
  refs : FrameReach.Refs c env m
  tame : CallProof.TamePlaces.HoldsTame m

theorem arrived (P : Program c ty sp bound) (run : RunTo c env ms t) (past : Past c env (ms t))
    (s : Supplies c env (ms t)) : Arrived c env (ms t) := by
  cases t with
  | zero =>
    rw [run.1]
    exact ⟨.start, P.tame⟩
  | succ j =>
    obtain ⟨src, step⟩ := run.2 j (Nat.lt_succ_self j)
    have reach := run.started (Nat.le_succ j)
    have here : RunTo c env ms j := ⟨run.1, fun i lt => run.2 i (Nat.lt_succ_of_lt lt)⟩
    obtain ⟨none_, rows⟩ := past _ _ _ reach step (.refl _)
    have targets := (copiesAndTargets P.inputs.accepts P.inputs.formed P.inputs.texts P.inputs.once P.entry rows here
      none_ (running_of_stepAt step)).2
    have tame := tame_before P here none_ rows
    have at_ := located P.inputs.accepts P.inputs.formed P.inputs.texts P.inputs.once reach none_
    have given : ∀ x, (ms j).strand? src.concerns = some x → FrameReach.Given c env (ms j) x src := by
      intro x look
      have idx : x.id = src.concerns := Lineage.foundId look
      have mem : x ∈ (ms j).strands := List.mem_of_find?_eq_some look
      cases src with
      | terminate => trivial
      | host i =>
        intro k d w nx mode
        change x.id = i at idx
        subst idx
        exact s.delivered.waiting _ _ x k d w nx reach step (.refl _) look mode
      | strand i =>
        change x.id = i at idx
        subst idx
        exact ⟨fun f fs store evs ctl frames mode idle ran =>
          row_local P here none_ rows s ⟨⟨reach, _, step, .refl _⟩, mem, mode, idle, ⟨fs, frames⟩, store, ran⟩,
          targets.refs.plain, targets.refs.result, targets.refs.host x mem⟩
    refine ⟨targets.refs.step reach step given, CallProof.TamePlaces.held_step (FrameReach.struct_reaches reach) step given
      (fun x look => at_.straight x (List.mem_of_find?_eq_some look)) (fun x f fs look idle mode frames => ?_)
      (tame j (Nat.le_refl j))⟩
    exact CallProof.TamePlaces.row_tame P.inputs P.reads P.releases P.names here none_ tame
      ⟨reach, running_of_stepAt step, look, idle, mode, fs, frames⟩

end Step

/-! ## The endpoint -/

private theorem history (reach : Reaches c env (Machine.start c) u) : ∃ ms t, RunTo c env ms t ∧ ms t = u := by
  obtain ⟨ys, ex⟩ := execution_of_reaches reach
  obtain ⟨ms, run, last, _⟩ := indexed ex
  exact ⟨ms, _, run, last⟩

private theorem wider {a : ActId} {stores : List Store} {red : List (CellPlaces × Place)} {p : Place}
    (h : LocalTo stores a [] p) : LocalTo stores a red p := by
  intro b n root
  rcases h b n root with own | ⟨_, no, _⟩ | through
  · exact .inl own
  · cases no
  · exact .inr (.inr through)

/-- **One machine further**: the endpoint's steps stay local where those of each
strict predecessor do. -/
theorem local_next (P : Program c ty sp bound) (s : Supplies c env z) (past : Past c env z) :
    RowsStayLocalIn c env z := by
  refine ⟨?_, s.delivered.waiting, ?_, ?_⟩
  · intro u st f callers store evs ctl taken mem mode idle frames ran
    obtain ⟨reach, n, step, rest⟩ := id taken
    obtain ⟨none_, rows⟩ := past u n (.strand st.id) reach step rest
    obtain ⟨ms, t, run, rfl⟩ := history reach
    exact row_local P run none_ rows s ⟨taken, mem, mode, idle, ⟨callers, frames⟩, store, ran⟩
  · intro u st f callers o h seen next p taken mem mode _ _ word
    have look := strand?_of_nodup (strandIds_nodup taken.1) mem
    have empty := (GuardPoints.noWords (c := c) (siteCode_guardsNameNoWord c.code) taken.1 look mode).1
    simp [empty] at word
  · intro u st f callers o h seen next b reads on mem mode frames len ran
    obtain ⟨reach, way⟩ := id on
    obtain ⟨ms, t, run, rfl⟩ := history reach
    have at_ := arrived P run (fun a b src first step rest => past a b src first step (rest.trans way)) (s.earlier way)
    have plain := WaitingOutside.waiting_plain P.inputs reach mem mode frames
    have grounds : Grounds (ms t) f (Home f) (ReadIn reads) :=
      ⟨at_.refs.plain, fun _ _ _ _ _ k _ => by
          unfold Home
          rw [show f.point.inside = none by simp only [SourcePt.inside, plain]]
          rfl,
        fun r h found q hq => (at_.tame r h found q hq).noWord,
        alike_of_none (s.outer.test _ st f callers o h seen next b reads on mem mode frames len ran)⟩
    have sources := test_sources (st := st) (holding := h.held o)
      (by rw [WaitingOutside.waiting_header reach mem mode frames]; exact header_fits P.names plain _) grounds ran
    exact ⟨fun taken => by
        obtain ⟨_, n, step, rest⟩ := id taken
        exact sources.2 (s.testRoutes _ st f reads
          ⟨taken, mem, ⟨callers, frames⟩, o, h, seen, next, b, mode, len, ran⟩
          (past _ n (.strand st.id) reach step rest).2 sources.1),
      fun r hr => wider (sources.1 r hr)⟩

/-- **Each step to an endpoint whose strict predecessors have taken no
permission names only places its frame may name**, in any environment. The
endpoint may be the first machine with a taken permission. -/
theorem local_before (P : Program c ty sp bound) (s : Supplies c env z) (none_ : Before c env NoneTaken z)
    (reach : Reaches c env (Machine.start c) z) : RowsStayLocalIn c env z := by
  suffices all : ∀ n (v : Machine SourcePt), Reaches c env (Machine.start c) v → Reaches c env v z → v.taken < n →
      RowsStayLocalIn c env v from all _ z reach (.refl z) (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ less => absurd less (Nat.not_lt_zero _)
  | succ n ih =>
    intro v first way less
    refine local_next P (s.earlier way) fun u w src from_ step rest => ?_
    have lt := StrandSteps.taken_lt from_ step
    have le := StrandSteps.taken_le (from_.tail step) rest
    exact ⟨none_ u w src from_ step (rest.trans way),
      ih u from_ (.step u w z src step (rest.trans way)) (by omega)⟩

open CallProof.InputReach

/-- A guard reads through the frame's existing bindings, including on a
false test and at the endpoint where no next step is required. -/
theorem guardHeld (P : Program c ty sp bound) (s : Supplies c env z) (none_ : Before c env NoneTaken z)
    {callers : List (Frame SourcePt)} {o : ObjId} {h : Atomic} {seen : List (Held × Nat)}
    {next : SourcePt} {b : Bool} {reads : List Access}
    (onPath : PassesThrough c env z u) (mem : st ∈ u.strands)
    (mode : st.mode = .atomic o h seen next) (frames : st.frames = f :: callers)
    (len : seen.length = h.words.length)
    (ran : evalTest (h.held o) (h.test (seen.map (·.1))) u.store [] = .ok (b, reads)) :
    ∀ a ∈ reads, ∀ i, a.place.root = .state i → HeldBy u.store f.act a.place := by
  obtain ⟨reach, way⟩ := id onPath
  have past : Past c env u := by
    intro m n src first step rest
    have back := rest.trans way
    have suffix : Reaches c env m z := .step _ _ _ src step back
    exact ⟨none_ _ _ _ first step back, local_before P (s.earlier suffix)
      (fun _ _ _ a e r => none_ _ _ _ a e (r.trans suffix)) first⟩
  have refs : FrameReach.Refs c env u := by
    obtain ⟨ms, t, run, eq⟩ := history reach
    rw [← eq] at past way ⊢
    exact (arrived P run past (s.earlier way)).refs
  let T := fun p : Place => ∀ i, p.root = .state i → HeldBy u.store f.act p
  have bindings : RowReaches.Bindings T f.act (fun _ => True) := by
    constructor
    · intro p path origin i root
      obtain ⟨x, v, found, q, hq, cov⟩ := origin i root
      exact ⟨x, v, found, q, hq, ov_covers_trans cov
        (ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩)⟩
    · intro x _ i root
      cases root
  have test : RowReaches.TestReach T (h.test (seen.map (·.1))) := by
    rw [WaitingOutside.waiting_header reach mem mode frames]
    exact header_bindings P.names (WaitingOutside.waiting_plain P.inputs reach mem mode frames) _ bindings
  have outside := s.outer.test u st f callers o h seen next b reads onPath mem mode frames len ran
  have values : ∀ p v, T p → p.path = [] → ReadIn reads p → u.store.root? p.root = some v →
      RowReaches.Within T v := by
    intro p v _ path read found q hq
    have ne : v.places ≠ [] := fun empty => by rw [empty] at hq; cases hq
    obtain ⟨a, x, root⟩ := refs.plain _ _ found ne
    rw [root] at found
    have whole : (⟨.binding a x, []⟩ : Place) = p :=
      congr (congrArg Place.mk root.symm) path.symm
    have own : a = f.act := Classical.byContradiction fun other =>
      ne (outside a x v (by rw [whole]; exact read) other found)
    rw [own] at found
    exact fun _ _ => ⟨x, v, found, q, hq, ov_covers_refl q⟩
  exact fun a ha => ((test.run values ran).2 a ha).resolve_left List.not_mem_nil

#print axioms guardHeld
#print axioms row_local
#print axioms local_before

end Kernel.LocalRows
