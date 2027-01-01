module

public import Whitefoot.CalleeRoles
public import Whitefoot.DescribeProof.MemberReadActs
public import Whitefoot.DescribeProof.MemberSavedPrefix
public import Whitefoot.OwnProofs.NamedModes
public import Whitefoot.SafetyProof.MemberControls
public import Whitefoot.SafetyProof.NamedStacks
public import Whitefoot.SafetyProof.WaitingPoints

/-!
# A statement's turn in the source's names

The projected run gives every statement to the activation that reached the
outermost site it stands in. Where the machine, read so, is the projected one
(`Before`), a turn at which a strand runs one of the source's own rows is one step
of the projected run too, and the machine after it is read so again, in the same
names. The strand runs a function's own statement (`Before.ownTurn`) or a
member's (`Before.memberTurn`). The names are those of the members running before
the turn, which an ordinary turn leaves running.
-/

@[expose] public section


namespace Kernel.MemberEntry

open NamedSteps DescribeProof.MemberStacks SourceJoins
open InOrder (stack)

variable {Ty : Type} {nodes : NodeMap SourcePt Ty} {g : Root → Root}
  {tests : StrandId → List Held → Test} {steps : StrandId → Nat → Nat}

/-- How the projected run reads a strand in the names `g`. -/
abbrev readStrand (nodes : NodeMap SourcePt Ty) (g : Root → Root) (tests : StrandId → List Held → Test)
    (steps : StrandId → Nat → Nat) : Strand SourcePt → Strand (InOrder.Point SourcePt) :=
  namedStrand g (fun q => .own (q.atSite g)) tests (namedStack nodes g) steps

theorem readStrand_origin (st : Strand SourcePt) : (readStrand nodes g tests steps st).origin = st.origin := by
  have top : ∀ (f : Frame SourcePt) gs, ∃ y ys,
      (InOrder.push nodes (namedFrame g f) gs).map statementSpeaker = y :: ys ∧ y.origin = f.origin := by
    intro f gs
    cases gs with
    | nil => exact ⟨_, _, rfl, rfl⟩
    | cons y ys =>
      rw [InOrder.push]
      split <;> exact ⟨_, _, rfl, rfl⟩
  have bottom : ∀ {X : Type} {x : Strand X}, x.frames = [] → x.origin = x.id := fun none_ => by
    simp only [Strand.origin, none_]
  have above : ∀ {X : Type} {x : Strand X} {f fs}, x.frames = f :: fs → x.origin = f.origin := fun some_ => by
    simp only [Strand.origin, some_]
  cases frames : st.frames with
  | nil =>
    exact (bottom (x := readStrand nodes g tests steps st) (congrArg (namedStack nodes g) frames)).trans
      (bottom frames).symm
  | cons f fs =>
    obtain ⟨y, ys, same, origin⟩ := top f (stack nodes (fs.map (namedFrame g)))
    exact (above (x := readStrand nodes g tests steps st)
      ((congrArg (namedStack nodes g) frames).trans same)).trans (origin.trans (above frames).symm)

/-! ## The test of an atomic statement -/

/-- The tests with strand `s`'s given. -/
def retest (tests : StrandId → List Held → Test) (s : StrandId) (test : List Held → Test) :
    StrandId → List Held → Test :=
  fun t => if t = s then test else tests t

/-- The test the control begins an atomic statement with, if it does. -/
def beginTest (test : List Held → Test) : Control SourcePt → List Held → Test
  | .atomicBegin _ header _ => header.test
  | _ => test

/-- A strand that runs rows holds no test yet. -/
theorem reading_retest {P Q : Type} {p : P → Q} {k : List (Frame P) → List (Frame Q)} {m : Machine P}
    {n : Machine Q} (h : Reading g (namedStrand g p tests k steps) m n) (once : (m.strands.map (·.id)).Nodup)
    {s : StrandId} {st : Strand P} (found : m.strand? s = some st) (runs : st.mode = .run)
    (test : List Held → Test) : Reading g (namedStrand g p (retest tests s test) k steps) m n := by
  refine h.reread fun x mem => ?_
  have mode : namedMode g p (tests x.id) x.mode = namedMode g p (retest tests s test x.id) x.mode := by
    by_cases same : x.id = s
    · have hit := OwnStep.find?_of_nodup once mem
      rw [same] at hit
      have eq : st = x := Option.some.inj (found.symm.trans hit)
      rw [← eq, runs] <;> rfl
    · have eq : retest tests s test x.id = tests x.id := by
        unfold retest
        exact ite_eq_right same
      rw [eq]
  exact congrArg (fun md => ({ namedStrand g p tests k steps x with mode := md } : Strand Q)) mode

/-! ## The row of a step -/

theorem step_row {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {a : Frame P} {as : List (Frame P)} (taken : stepBy c env m s = some m') (found : m.strand? s = some st)
    (owes : st.pending = []) (runs : st.mode = .run) (frames : st.frames = a :: as) :
    m.ended = none ∧ ∃ t evs ctl, execRow st.reach (Code.rowAt c a.point a.act) m.store [] = .ok t evs ctl := by
  obtain ⟨m₁, es, ran⟩ := stepBy_next taken
  obtain ⟨live, ⟨st', hit, active⟩, going⟩ := stepStrand_next_shape ran
  obtain rfl : st = st' := Option.some.inj (found.symm.trans hit)
  rw [stepStrand_row live found active going owes runs] at ran
  refine ⟨live, ?_⟩
  have go : ∀ x : Strand P, x.frames = a :: as → rowStep c env m x = .next m₁ es →
      ∃ t evs ctl, execRow x.reach (Code.rowAt c a.point a.act) m.store [] = .ok t evs ctl := by
    intro x top row
    unfold rowStep at row
    rw [top] at row
    cases is : execRow x.reach (Code.rowAt c a.point a.act) m.store [] with
    | ok t evs ctl => exact ⟨t, evs, ctl, rfl⟩
    | stuck why =>
      simp only [is] at row
      cases row
  exact go { st with steps := st.steps + 1 } frames ran

/-- The points a control goes on at and enters, beside those of the control it
follows. -/
theorem along_points {f : Root → Root} {G : SourcePt → Prop} {d d' : Control SourcePt}
    (along : RowsAlong.ControlAlong f d d') (onto : d.Onto G) :
    (∀ q ∈ d'.continuations, G q) ∧ ∀ e ∈ d'.entries, G e := by
  have one : ∀ {x : SourcePt}, G x → ∀ q ∈ [x], G q := fun h q mem => by
    rw [List.mem_singleton.mp mem]
    exact h
  have none_ : ∀ q ∈ ([] : List SourcePt), G q := fun _ mem => absurd mem List.not_mem_nil
  cases along <;> first
    | exact ⟨none_, none_⟩
    | exact ⟨one onto, none_⟩
    | exact ⟨none_, one onto⟩
    | exact ⟨one onto.2, one onto.1⟩

/-! ## The machine before the turn -/

/-- The tests are those the waiting atomic statements have in the source. -/
def Tested (m : Machine SourcePt) (tests : StrandId → List Held → Test) : Prop :=
  ∀ x ∈ m.strands, ∀ o h seen next, x.mode = .atomic o h seen next → tests x.id = h.test

/-- The machine before turn `i` is the projected one `n` in the names of the
members running. -/
structure Stood (b : Started SiteCode) (env env' : Env) (ms : Nat → Machine SourcePt) (i : Nat)
    (nodes : NodeMap SourcePt Ty) (tests : StrandId → List Held → Test) (steps : StrandId → Nat → Nat)
    (n : Machine (InOrder.Point SourcePt)) : Prop where
  run : RunTo b env ms i
  none_ : NoneTaken (ms i)
  same : env'.inputs = env.inputs
  read : Reading (viewNames (ms i).running) (readStrand nodes (viewNames (ms i).running) tests steps) (ms i) n
  zero : ∀ s, steps s 0 = 0
  ready : n.exhausted env' = false
  bare : n.memberWindows = []
  tested : Tested (ms i) tests

/-- The same before a turn that strand `s` takes. -/
structure Before (b : Started SiteCode) (env env' : Env) (ms : Nat → Machine SourcePt) (i : Nat)
    (nodes : NodeMap SourcePt Ty) (tests : StrandId → List Held → Test) (steps : StrandId → Nat → Nat)
    (n : Machine (InOrder.Point SourcePt)) (s : StrandId) : Prop
    extends Stood b env env' ms i nodes tests steps n where
  stay : RowsStayLocalIn b env (ms (i + 1))
  taken : stepBy b env (ms i) s = some (ms (i + 1))

/-- The projected run takes the turn, and is read so after it, with the test of
each waiting atomic statement. -/
def Turned (b : Started SiteCode) (env' : Env) (ms : Nat → Machine SourcePt) (i : Nat)
    (nodes : NodeMap SourcePt Ty) (steps : StrandId → Nat → Nat) (n : Machine (InOrder.Point SourcePt))
    (s : StrandId) (st : Strand SourcePt) : Prop :=
  ∃ n' tests', stepBy (InOrder.Program.mk b) env' n s = some n' ∧
    Reading (viewNames (ms i).running)
      (readStrand nodes (viewNames (ms i).running) tests' (NamedSteps.tick steps s st.steps)) (ms (i + 1)) n' ∧
    Tested (ms (i + 1)) tests'

section Tests

variable {b : Started SiteCode} {env : Env} {m m' : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}

/-- A turn that runs no row begins no atomic statement. -/
theorem Tested.kept (old : Tested m tests) (reach : Reaches b env (Machine.start b) m)
    (step : stepBy b env m s = some m') (found : m.strand? s = some st)
    (idle : ¬ (st.pending = [] ∧ st.mode = .run)) : Tested m' tests := by
  intro x mem o h seen next mode
  have look := strand?_of_nodup (strandIds_nodup (reach.tail (s := .strand s) step)) mem
  by_cases own : x.id = s
  · rw [own] at look
    have id_ : st.id = s := StepWalk.found_id found
    rcases (StepHistory.modeAfter step found look mode).2.2 with ⟨_, _, _, _, _, _, ran⟩ | ⟨seen', was, _⟩
    · exact absurd ⟨ran.owes, ran.mode⟩ idle
    · rw [own.trans id_.symm]
      exact old st (List.mem_of_find?_eq_some found) o h seen' next was
  · have was := StepHistory.modeOther (src := .strand s) reach step own look mode
    exact old x (List.mem_of_find?_eq_some was) o h seen next mode

/-- After a turn that runs a row, the test of the strand that took it is the
one the row's control gives, where it begins an atomic statement. -/
theorem Tested.row (old : Tested m tests) (reach : Reaches b env (Machine.start b) m)
    (step : stepBy b env m s = some m') (found : m.strand? s = some st) (runs : st.mode = .run)
    {a : Frame SourcePt} {as : List (Frame SourcePt)} (frames : st.frames = a :: as) {t : Store}
    {evs : List RowEvent} {ctl : Control SourcePt}
    (row : execRow st.reach (Code.rowAt b a.point a.act) m.store [] = .ok t evs ctl) {test : List Held → Test}
    (begins : ∀ o h q, ctl = .atomicBegin o h q → test = h.test) : Tested m' (retest tests s test) := by
  intro x mem o h seen next mode
  have look := strand?_of_nodup (strandIds_nodup (reach.tail (s := .strand s) step)) mem
  unfold retest
  by_cases own : x.id = s
  · rw [own] at look
    rw [ite_eq_left own]
    rcases (StepHistory.modeAfter step found look mode).2.2 with ⟨_, _, _, _, _, _, ran⟩ | ⟨_, was, _⟩
    · obtain ⟨rfl, _⟩ := List.cons.inj (ran.frames.symm.trans frames)
      cases ran.row.symm.trans row
      exact begins o h next rfl
    · rw [runs] at was
      cases was
  · rw [ite_eq_right own]
    have was := StepHistory.modeOther (src := .strand s) reach step own look mode
    exact old x (List.mem_of_find?_eq_some was) o h seen next mode

end Tests

namespace Stood

variable {b : Started SiteCode} {ty : SourceTyping} {env env' : Env} {ms : Nat → Machine SourcePt} {i : Nat}
  {n : Machine (InOrder.Point SourcePt)}

theorem orders (B : Stood b env env' ms i nodes tests steps n) : SameOrders env env' :=
  ⟨congrArg (·.sharedOrder) B.same, congrArg (·.hostOrder) B.same, congrArg (·.handleEndOrder) B.same,
    congrArg (·.firstEnd) B.same, congrArg (·.termination) B.same⟩

theorem reach (B : Stood b env env' ms i nodes tests steps n) : Reaches b env (Machine.start b) (ms i) :=
  B.run.started (Nat.le_refl i)

theorem placed (B : Stood b env env' ms i nodes tests steps n) (I : CalleeRows.Inputs b ty) :
    Located b.code (ms i) :=
  located I.accepts I.formed I.texts I.once B.reach B.none_

end Stood

namespace Before

variable {b : Started SiteCode} {ty : SourceTyping} {env env' : Env} {ms : Nat → Machine SourcePt} {i : Nat}
  {n : Machine (InOrder.Point SourcePt)} {s : StrandId} {st : Strand SourcePt} {a : Frame SourcePt}
  {as : List (Frame SourcePt)}

/-- No member's names move an activation that has not begun. -/
theorem fixed_next {c : SiteCode} {m : Machine SourcePt} (here : Located c m) (o : StrandId) :
    Fixed (viewNames m.running) (o, (m.counts o).acts) :=
  here.absent fun mem => absurd (here.inv.inv.acts _ mem).1 (Nat.lt_irrefl _)

theorem fixed_child {c : SiteCode} {m : Machine SourcePt} (here : Located c m) (o : StrandId) :
    Fixed (viewNames m.running) (o ++ [(m.counts o).started], 0) :=
  here.absent (FrameSites.fresh_absent here.inv.inv ⟨_, Nat.le_refl _, rfl⟩).2

/-- The host gives values for the calls the run makes [HOST-3]. -/
theorem delivers (B : Before b env env' ms i nodes tests steps n s) (found : (ms i).strand? s = some st)
    (owes : st.pending = []) (runs : st.mode = .run) (frames : st.frames = a :: as) {t : Store}
    {evs : List RowEvent} {ctl : Control SourcePt}
    (row : execRow st.reach (Code.rowAt b a.point a.act) (ms i).store [] = .ok t evs ctl) :
    ∀ fn vs dest writes q, ctl = .host fn vs false dest writes q →
      Delivers g env env' a.origin ((ms i).counts a.origin).hostCalls writes.length := by
  rintro fn vs dest writes q rfl
  have id_ : st.id = s := by simpa using List.find?_some found
  have took : stepBy b env (ms i) st.id = some (ms (i + 1)) := by
    rw [id_]
    exact B.taken
  obtain ⟨value, _⟩ := B.stay.1 (ms i) st a as t evs _ ⟨B.reach, _, took, .refl _⟩
    (List.mem_of_find?_eq_some found) runs owes frames row
  exact .ofValues B.same value

/-- The turn of a row whose control, and the stack after it, the projected run
has in the other names. -/
theorem turns (B : Before b env env' ms i nodes tests steps n s) (here : Located b.code (ms i))
    (found : (ms i).strand? s = some st) (owes : st.pending = []) (runs : st.mode = .run)
    (frames : st.frames = a :: as) {y : Frame (InOrder.Point SourcePt)} {ys : List (Frame (InOrder.Point SourcePt))}
    (stack : namedStack nodes (viewNames (ms i).running) (a :: as) = y :: ys) (origin : y.origin = a.origin)
    {t : Store} {evs : List RowEvent} {ctl ctl' : Control SourcePt} {pt : SourcePt}
    (row : execRow st.reach (Code.rowAt b a.point a.act) (ms i).store [] = .ok t evs ctl)
    (row' : execRow st.reach (Code.rowAt (InOrder.Program.mk b) y.point y.act) n.store [] =
      .ok (t.renamed (viewNames (ms i).running)) (evs.map (RowEvent.renamed (viewNames (ms i).running)))
        (InOrder.control pt none ctl'))
    {L : SourcePt → SourcePt → Prop} {E : SourcePt → Prop}
    (beside : Beside (viewNames (ms i).running) L ctl ctl')
    (after : Stacks (viewNames (ms i).running) L E (fun q => .own (q.atSite (viewNames (ms i).running)))
      (namedStack nodes (viewNames (ms i).running)) (ms i).counts a as y ys)
    (alone : staysInside ctl' = false → Alone (viewNames (ms i).running) L E
      (namedStack nodes (viewNames (ms i).running)) (ms i).counts a as y ys)
    (enters : ∀ e ∈ ctl'.entries, E e)
    (begins : ∀ o h q, ctl = .atomicBegin o h q → beginTest (tests s) ctl' = h.test) :
    Turned b env' ms i nodes steps n s st := by
  have mem := List.mem_of_find?_eq_some found
  have straight : st.redirect = [] := by
    have flat := here.straight st mem
    unfold Strand.reach at flat
    split at flat <;> exact flat
  have clean := reached_bare B.reach
  have windows : (ms i).memberWindows = [] := by
    rw [← clean]
    rfl
  have own : st.windows = [] := by
    have at_ : st ∈ (ms i).unrecorded.strands := by
      rw [clean]
      exact mem
    obtain ⟨x, _, same⟩ := List.mem_map.mp at_
    rw [← same]
    rfl
  have retold := reading_retest B.read here.inv.nd found runs (beginTest (tests s) ctl')
  have test : retest tests s (beginTest (tests s) ctl') s = beginTest (tests s) ctl' := by
    unfold retest
    exact ite_eq_left rfl
  have on := beside.onward (pt := pt) (test := beginTest (tests s) ctl') after alone enters
    (namedStack_empty nodes _) (fixed_next here _) (fixed_child here _)
    (fun o header q eq => congrArg (beginTest (tests s)) eq) (B.delivers found owes runs frames row)
  obtain ⟨n', step, next⟩ := retold.stepRow ⟨viewNames_rootMap _, viewNames_injective _⟩ (namedStack_empty nodes _)
    B.zero readStrand_origin B.orders here.inv.nd B.taken B.ready found owes runs straight frames stack origin
    row row' (.inr ⟨windows, own, appliesNoWindow_free _ _ _⟩) (.inr ⟨B.bare, own, appliesNoWindow_free _ _ _⟩)
    (by rw [test]; exact on)
  exact ⟨n', _, step, next, B.tested.row B.reach B.taken found runs frames row begins⟩

/-! ## A function's own statement -/

theorem good (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (found : (ms i).strand? s = some st) (frames : st.frames = a :: as) : b.code.Good a.point :=
  (SourceStops.settled (siteCode_rowsSettle (c := b) I.accepts I.formed (sitesFollow_of_formed I.formed) I.texts
    I.once) B.reach st (List.mem_of_find?_eq_some found)).1 a (by rw [frames]; exact List.mem_cons_self)

private theorem begun {pt q : SourcePt} {d : Control SourcePt} {o : ObjId} {h : Atomic}
    (ends : InOrder.control pt none d = .atomicBegin o h (.own q)) : d = .atomicBegin o h q := by
  cases d with
  | atomicBegin _ _ _ =>
    simp only [InOrder.control] at ends
    cases ends
    rfl
  | overlap ms _ _ => cases ms <;> simp [InOrder.control] at ends
  | _ => simp [InOrder.control] at ends

/-- A turn at a statement of a function's own activation. -/
theorem ownTurn (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (rd : RowsAlong.ReaderFollows b.code.base.params) (found : (ms i).strand? s = some st)
    (owes : st.pending = []) (runs : st.mode = .run) (frames : st.frames = a :: as)
    (caller : a.point.caller = none) (site : b.code.siteAt a.point = none)
    (ord : MemberSelections.Ordinary b.code a.point) : Turned b env' ms i nodes steps n s st := by
  have here := B.placed I
  have mem := List.mem_of_find?_eq_some found
  have fixed : Fixed (viewNames (ms i).running) a.act := here.fixed mem frames (by simp [SourcePt.inside, caller])
  obtain ⟨live, t, evs, ctl, row⟩ := step_row B.taken found owes runs frames
  have is : b.code.rowAt a.point a.act =
      sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act := by
    simp [SiteCode.rowAt, site, caller, MemberSelections.ordinary ord]
  have ran : execRow st.reach (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act)
      (ms i).store [] = .ok t evs ctl := by
    rw [← is]
    exact row
  have names : Names (viewNames (ms i).running) := ⟨viewNames_rootMap _, viewNames_injective _⟩
  have along : RowsAlong.Follows (viewNames (ms i).running)
      (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act)
      (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act) :=
    RowsAlong.sourceRow_along fixed rd names.map a.point
  have straight : st.redirect = [] := by
    have flat := here.straight st mem
    unfold Strand.reach at flat
    split at flat <;> exact flat
  obtain ⟨ctl', follows, ran'⟩ := B.read.mappedRow names (namedStrand_map _ _ _ (namedStack_empty nodes _))
    (fun _ => trivial) straight (fun _ _ _ => trivial) along (pt := a.point) ran
  have onward : RowFinishes (Kernel.Onward b.code.base.source a.point a.act)
      (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act) :=
    OwedRows.sourceRow_onward I.accepts I.texts (good_steady (B.good I found frames) caller)
  obtain ⟨goes, enters⟩ := along_points follows (own_execRow_finishes st.reach onward ran).2
  have begins : ∀ o h q, ctl = .atomicBegin o h q → beginTest (tests s) ctl' = h.test := by
    rintro o h q rfl
    cases follows with
    | atomicBegin _ _ _ =>
      have given := own_execRow_finishes st.reach (b.code.givesHeaders a.point a.act) row
      have read := ran'
      rw [InOrder.exec] at read
      cases out : execRow st.reach (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act)
          n.store [] with
      | stuck why =>
        rw [out] at read
        cases read
      | ok t' evs' d =>
        rw [out] at read
        injection read with _ _ ends
        have given' := own_execRow_finishes st.reach (b.code.givesHeaders a.point a.act) (s := n.store) (by
          show execRow st.reach (b.code.rowAt a.point a.act) n.store [] = _
          rw [is]
          exact out)
        rw [begun ends] at given'
        have here := congrArg Atomic.test given
        have there := congrArg Atomic.test given'
        exact there.trans here.symm
  refine B.turns here found owes runs frames (namedStack_plain caller as) rfl row (pt := a.point) (ctl' := ctl')
    ?_ (beside_plain follows fun q at_ => ⟨rfl, (goes q at_).1⟩) plainStacks (fun _ => plainAlone caller fixed)
    (fun e at_ => (enters e at_).1) begins
  show execRow st.reach (InOrder.row (InOrder.control a.point none) (b.code.rowAt a.point a.act)) n.store [] = _
  rw [is]
  exact ran'

/-! ## A member's statement -/

/-- The row of a member's ordinary statement is the source's row under the names
the member gives its places. -/
theorem member_row {c : SiteCode} {pt : SourcePt} {w : MemberAt} {own : ActId} (site : c.siteAt pt = none)
    (caller : pt.caller = some (.member w)) (has : c.hasMember w = true) (phase : pt.phase ≠ memberReturnPhase)
    (ord : MemberSelections.Ordinary c.marking { pt with caller := none }) :
    c.rowAt pt own =
      w.row own (sourceRowOf c.marking.base.params c.base.source posInfo { pt with caller := none } own) := by
  simp only [SiteCode.rowAt, site, caller, has, phase, MemberSelections.ordinary ord, ite_true, ite_false,
    beq_iff_eq]
  rfl

private theorem site_apart {c : SiteCode} {pt : SourcePt} {w : MemberAt} (caller : pt.caller = some (.member w)) :
    c.siteAt { pt with caller := some (.member w.atSite) } = c.siteAt pt := by
  unfold SiteCode.siteAt
  refine congrArg (fun p => c.sites.find? p) (funext fun s => ?_)
  simp only [caller]
  cases s.form <;> rfl

/-- What the row of a member's statement ends with goes on at points whose
statements the projected run has too. -/
def GoesOn (b : Started SiteCode) (nodes : NodeMap SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt)
    (a : Frame SourcePt) : Prop :=
  ∀ t evs ctl, execRow st.reach (Code.rowAt b a.point a.act) m.store [] = .ok t evs ctl →
    ∀ q ∈ ctl.continuations, nodes.memberEnd (q.atSite (viewNames m.running)) = none

/-- A turn at a statement of a member, whose frame stands on that of the
activation that reached its site. The member goes on after it. -/
theorem memberTurn (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (entry : (Code.entryStart (P := SourcePt) b).Formed) (rd : RowsAlong.ReaderFollows b.code.base.params)
    (stay : MembersStayInRegion b.code) (found : (ms i).strand? s = some st) (owes : st.pending = [])
    (runs : st.mode = .run) (frames : st.frames = a :: as) {w : MemberAt}
    (caller : a.point.caller = some (.member w)) (site : b.code.siteAt a.point = none)
    (phase : a.point.phase ≠ memberReturnPhase)
    (ord : MemberSelections.Ordinary b.code.marking { a.point with caller := none })
    (here_ : nodes.memberEnd (a.point.atSite (viewNames (ms i).running)) = none)
    (goesOn : GoesOn b nodes (ms i) st a)
    (apart : a.act ≠ w.base) (dests : a.dests = []) (children : a.children = [])
    {y : Frame (InOrder.Point SourcePt)} {ys : List (Frame (InOrder.Point SourcePt))}
    (below : stack nodes (as.map (namedFrame (viewNames (ms i).running))) = y :: ys) (base : y.act = w.base) :
    Turned b env' ms i nodes steps n s st := by
  have here := B.placed I
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨live, t, evs, ctl, row⟩ := step_row B.taken found owes runs frames
  have valid := B.good I found frames
  simp only [SiteCode.Good, caller] at valid
  obtain ⟨has, valid⟩ := valid
  obtain ⟨steady, inside⟩ := valid phase
  have follow := sitesFollow_of_formed I.formed
  have local_ : RowsStayLocalIn b env (ms i) :=
    MemberRestriction.localRows (.step _ _ _ (.strand s) B.taken (.refl _)) B.stay
  obtain ⟨xs, zs, running, others, named, _⟩ := memberRowAt I.accepts I.formed I.texts I.once entry local_ B.run
    B.none_ rd mem runs frames site caller phase ord live
  have held := named.seen.held
  obtain ⟨split, fixed⟩ := viewNames_member others
  let f : Root → Root := viewNames (xs ++ zs) ∘ w.inBase a.act
  have all : viewNames (ms i).running = viewNames (xs ++ zs) ∘ w.exchange a.act := by rw [running, split]
  have reads : w.Reads a.act (viewNames (ms i).running) f := by
    rw [all]
    exact w.reads a.act _
  have to : ∀ x, f (.binding a.act x) = .binding w.base x := fun x =>
    (congrArg (viewNames (xs ++ zs)) (w.inBase_own a.act x)).trans (fixed x)
  have map : RootMap f := (viewNames_rootMap _).comp (w.inBase_rootMap a.act)
  have source : RowsAlong.Follows f
      (sourceRowOf b.code.marking.base.params b.code.base.source posInfo { a.point with caller := none } a.act)
      (sourceRowOf b.code.marking.base.params b.code.base.source posInfo { a.point with caller := none } w.base) :=
    RowsAlong.sourceRow_along to (rd.marking (c := b.code)) map _
  have ended := along_ends source (member_ends I.accepts follow I.texts rd stay inside steady a.act)
  have along := rows_atSite w a.act reads (fun d d' both => by
    obtain ⟨along, stays, _⟩ := both
    cases along <;> first | exact ⟨rfl, rfl⟩ | cases stays) ended
  have is := member_row (own := a.act) site caller has phase ord
  have ran : execRow st.reach (w.row a.act (sourceRowOf b.code.marking.base.params b.code.base.source posInfo
      { a.point with caller := none } a.act)) (ms i).store [] = .ok t evs ctl := by
    rw [← is]
    exact row
  have names : Names (viewNames (ms i).running) := ⟨viewNames_rootMap _, viewNames_injective _⟩
  have straight : st.redirect = [] := by
    have flat := here.straight st mem
    unfold Strand.reach at flat
    split at flat <;> exact flat
  obtain ⟨ctl', follows, ran'⟩ := B.read.mappedRow names (namedStrand_map _ _ _ (namedStack_empty nodes _))
    (fun _ => rfl) straight held along (pt := a.point.atSite (viewNames (ms i).running)) ran
  obtain ⟨d, d', rfl, rfl, follows, stays, onto, mine⟩ := follows
  obtain ⟨goes, enters⟩ := along_points follows onto
  have next : ∀ q ∈ d'.continuations, SameMember nodes w (w.next q) (w.atSite.next q) := by
    intro q at_
    have plain := (goes q at_).1
    refine ⟨q, plain, rfl, rfl, ?_⟩
    rw [← (next_atSite (g := viewNames (ms i).running) w plain).1]
    refine goesOn t evs _ row _ ?_
    have same : d'.continuations = d.continuations := by cases follows <;> rfl
    rw [same] at at_
    have moved : (w.control a.act d).continuations = d.continuations.map w.next := by cases d <;> rfl
    rw [moved]
    exact List.mem_map_of_mem at_
  have within : a.point.inside = some w := by simp [SourcePt.inside, caller]
  have called : a.point.callAct? = none := by simp [SourcePt.callAct?, caller]
  have placed : a.point.atSite (viewNames (ms i).running) =
      { a.point with caller := some (.member w.atSite) } := by
    unfold SourcePt.atSite
    rw [caller] <;> rfl
  refine B.turns here found owes runs frames
    (namedStack_member within called apart dests children here_ below base) rfl row
    (pt := a.point.atSite (viewNames (ms i).running)) (ctl' := w.atSite.control w.base d') ?_
    (beside_member w a.act reads map to follows stays next fun ends rel q eq e at_ x name root _ _ =>
      mine ends rel q eq e at_ x name root)
    (memberStacks apart dests children below base) ?_ ?_ ?_
  · show execRow st.reach (InOrder.row (InOrder.control (a.point.atSite (viewNames (ms i).running)) none)
      (b.code.rowAt (a.point.atSite (viewNames (ms i).running)) w.base)) n.store [] = _
    have there : b.code.rowAt (a.point.atSite (viewNames (ms i).running)) w.base =
        w.atSite.row w.base (sourceRowOf b.code.marking.base.params b.code.base.source posInfo
          { a.point with caller := none } w.base) := by
      rw [placed]
      exact member_row (pt := { a.point with caller := some (.member w.atSite) }) ((site_apart caller).trans site)
        rfl has phase ord
    rw [there]
    exact ran'
  · intro leaves
    have same : staysInside (w.atSite.control w.base d') = staysInside d := by cases follows <;> rfl
    rw [same, stays] at leaves
    cases leaves
  · intro e at_
    have same : (w.atSite.control w.base d').entries = d'.entries := by cases d' <;> rfl
    rw [same] at at_
    exact (enters e at_).1
  · intro o h q is
    have role : a.point.caller ≠ none := by
      rw [caller]
      exact Option.some_ne_none _
    exact absurd ⟨o, h, q, is⟩
      (own_execRow_finishes st.reach (WaitingOutside.quiet I.formed (B.good I found frames) role a.act) row)

end Before

#print axioms Before.turns
#print axioms Before.ownTurn
#print axioms Before.memberTurn

end Kernel.MemberEntry
