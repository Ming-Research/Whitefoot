module

public import Whitefoot.CallProof.InputSlots

/-!
# What the private references of a running member are to

The private reference of a member to a binding outside it names that binding in
the activation that has it, as the launch gave it, for as long as the member
runs (`outer_slot`). A member that is a call has such references only to the
bindings its operands are written with, and is at its entry only until it calls
(`call_slot`). `madeMember` says which statement or loop body a member is.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.CallProof.InputLinks

open DescribeProof.MemberStacks RowReasons SourceJoins EndOf ReadyArrivalsProof InputSlots

section Machine

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {m n : Machine P} {t i j k : Nat}
  {a : ActId} {s : StrandId} {st : Strand P} {g : Frame P} {entries : Launch.Entries P} {cells : List Cell}
  {next : P} {e : P × Launch.Args}

/-- A launch whose step succeeds runs the row that launches. -/
theorem ready (step : stepBy c env m st.id = some n) (site : AtSite c m st g entries cells next) :
    ∃ fs u evs, Launch.Running c env m st g fs u evs (.overlap entries cells next) := by
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, here, active⟩, room⟩ := stepStrand_next_shape raw
  obtain ⟨look, pend, mode, ⟨fs, top⟩, u, evs, exec⟩ := site
  obtain rfl := Option.some.inj (look.symm.trans here)
  exact ⟨fs, u, evs, live, look, active, room, pend, mode, top, exec⟩

/-- A launch binds to each member what its entry lists, in either schedule. -/
theorem batch (begins : BeginsAt c env m s st g n a) (site : AtSite c m st g entries cells next) :
    ∃ taken extra u, Launch.Installed m n g.origin taken entries extra u := by
  have same := StepWalk.found_id begins.running.2.2.1
  have step := begins.step
  rw [← same] at step
  obtain ⟨fs, u, evs, run⟩ := ready step site
  have ok := Launch.reachedValid begins.running.1
  cases choice : env.overlap g.origin (m.counts g.origin).sites with
  | false => exact ⟨_, _, _, (Launch.orderedLaunch ok run choice step).1⟩
  | true =>
    have left := Launch.takenExact run choice step
    have parent := left.parentAt (List.mem_of_find?_eq_some run.lookup) rfl
    exact ⟨_, _, _, (Launch.takenLaunch ok run choice step parent rfl).1⟩

/-- An activation that exists has existed since it got its number. -/
theorem lived (run : RunTo c env ms t) (had : FrameStep.Allocated (ms i) a) (le : i ≤ t)
    (live : a ∈ (ms t).store.acts) : a ∈ (ms i).store.acts := by
  apply Classical.byContradiction
  intro gone
  have all : ∀ k, i ≤ k → k ≤ t → FrameStep.Allocated (ms k) a ∧ a ∉ (ms k).store.acts := by
    intro k
    induction k with
    | zero =>
      intro lo _
      obtain rfl := Nat.le_zero.mp lo
      exact ⟨had, gone⟩
    | succ k ih =>
      intro lo hi
      rcases Nat.lt_or_eq_of_le lo with lt | rfl
      · obtain ⟨old, no⟩ := ih (Nat.le_of_lt_succ lt) (Nat.le_of_succ_le hi)
        obtain ⟨src, step⟩ := run.2 k hi
        have inv := FrameStep.inv_reaches (run.started (Nat.le_of_succ_le hi)) (FrameStep.inv_start c)
        refine ⟨FrameReach.allocated_grows inv step old, fun mem => ?_⟩
        rcases (FrameStep.stepAt_rel inv step).numbered a mem with here | fresh
        · exact no here
        · exact fresh old
      · exact ⟨had, gone⟩
  exact (all t le (Nat.le_refl t)).2 live

/-- **The private reference of a member is what its launch bound.** -/
theorem slot_bound (run : RunTo c env ms t) (rows : RowsClear c env ms t) (early : j < t)
    (live : a ∈ (ms t).store.acts) (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) a)
    (site : AtSite c (ms j) st g entries cells next) (index : entries[i]? = some e)
    (named : a = (g.origin ++ [((ms j).counts g.origin).started + i], 0)) (x : String) :
    (ms t).store.root? (.binding a ("%arg." ++ x)) = (bindArgs {} a e.2).root? (.binding a ("%arg." ++ x)) := by
  obtain ⟨_, _, _, installed⟩ := batch begins site
  have at_ := installed.entry i e index
  dsimp only at at_
  rw [← named] at at_
  obtain ⟨_, _, born, args⟩ := at_
  have here := args _ (plainName_append (w := "%arg.") (by decide +kernel) (by decide +kernel) x)
  have inv := FrameStep.inv_reaches (run.started early) (FrameStep.inv_start c)
  have kept := slotStays run rows (j := j + 1) x t early (Nat.le_refl t) fun k lo hi =>
    lived run (allocated_along (run.started early) (run.reaches lo hi) (inv.acts a born)) hi live
  exact kept.trans here

end Machine

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {t j : Nat} {ty : SourceTyping}
  {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {a : ActId} {q : SourcePt}

/-! ## Which member an entry is -/

/-- Each entry that is a member with rows of its own is the one that the launch
makes of a statement of the run, or of the loop's body. -/
def Made (src : Source) (x : SourceSite) (g : Frame SourcePt) (entries : Launch.Entries SourcePt) : Prop :=
  ∃ f, src.fn? x.fn = some f ∧ ∀ e ∈ entries, ∀ w, e.1.inside = some w →
    (x.form = .run ∧ ∃ p ∈ x.positions, ∃ pi, posInfo f p = some pi ∧
      w = runMember x.fn f g.point.inside g.act p pi (g.point.refs.map (·.1))) ∨
    (x.form ≠ .run ∧ ∃ pi, posInfo f x.first = some pi ∧
      w = loopMember x.fn f g.point.inside g.act x.first pi (g.point.refs.map (·.1)))

/-- How the row at a site goes on: never at the entry of a member. -/
def Shape (src : Source) (x : SourceSite) (g : Frame SourcePt) : Control SourcePt → Prop
  | .goto next => next.callAct? = none
  | .overlap entries _ next => next.callAct? = none ∧ Made src x g entries
  | _ => False

private theorem siteShape (prm : RowParams) (src : Source) (x : SourceSite) (g : Frame SourcePt) :
    RowFinishes (Shape src x g) (siteRow prm src x g.point g.act) := by
  have back : ∀ q : SourcePt, q.caller = none → (backTo g.point.inside q).callAct? = none :=
    fun _ h => (back_inside _ h).2
  unfold siteRow
  split
  · exact .outside _
  rename_i body fn
  split
  · rename_i runForm
    split
    rotate_left
    · refine readRefs_finishes _ (fun _ => .finish _ ?_) _ _
      rfl
    split
    · exact .outside _
    rename_i entries ok
    split
    · exact .outside _
    refine .finish _ ⟨back _ rfl, body, fn, ?_⟩
    intro e he w inside
    obtain ⟨p, at_, made⟩ := SourceCopies.mapM_ok_mem ok e he
    unfold siteMember at made
    split at made
    · cases made
    rename_i pi info
    split at made
    · cases made
    split at made
    · cases made
    split at made
    · cases made
      cases inside
    · cases made
      rw [next_inside] at inside
      cases inside
      exact .inl ⟨runForm, p, at_, pi, info, rfl⟩
  · have other : x.form ≠ .run := by
      intro h
      first
        | contradiction
        | (rename_i no; exact no h)
        | simp_all
    split
    · rename_i info _ _
      refine .finish _ ⟨back _ rfl, body, fn, ?_⟩
      intro e he w inside
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      rw [next_inside] at inside
      cases inside
      exact .inr ⟨other, _, info, rfl⟩
    · exact .outside _

theorem siteMade {m : Machine SourcePt} {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    (site : AtSite c m st g entries cells next) :
    ∃ x, c.code.siteAt g.point = some x ∧ Made c.code.base.source x g entries := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨x, found, _⟩ := SiteCode.launch_row (c := c.code) row
  have shape : Shape c.code.base.source x g (.overlap entries cells next) := by
    change execRow st.reach (c.code.rowAt g.point g.act) _ [] = _ at row
    simp only [SiteCode.rowAt, found] at row
    exact own_execRow_finishes _ (siteShape _ _ x g) row
  exact ⟨x, found, shape.2⟩

/-! ## The entry of a member that is a call -/

/-- Before turn `t` a launch began activation `a` at point `q`. -/
def Launched (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (t : Nat) (a : ActId) (q : SourcePt) :
    Prop :=
  ∃ j < t, ∃ s st g, BeginsAt c env (ms j) s st g (ms (j + 1)) a ∧
    ∃ entries cells next, AtSite c (ms j) st g entries cells next ∧
      ∃ (i : Nat) (e : SourcePt × Launch.Args), entries[i]? = some e ∧
        a = (g.origin ++ [((ms j).counts g.origin).started + i], 0) ∧ e.1 = q

/-- A frame at the entry of a member that is a call is where its launch put it. -/
def Entered (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (t : Nat) (a : ActId) (q : SourcePt) :
    Prop :=
  c.code.Good q ∧ ∀ b, q.callAct? = some b → q.phase = 0 → Launched c env ms t a q

private theorem apart (good : c.code.Good q) (none_ : q.callAct? = none) : Entered c env ms t a q :=
  ⟨good, fun b is => by rw [none_] at is; cases is⟩

private theorem bare (h : q.memberOf = none) : q.callAct? = none := by
  cases is : q.callAct? with
  | none => rfl
  | some b => simp [SourcePt.memberOf, is] at h

private theorem called_role {b : ActId} (h : q.callAct? = some b) : q.caller = some (.call b) ∧ q.inside = none := by
  have role : q.caller = some (.call b) := by
    unfold SourcePt.callAct? at h
    split at h
    · rename_i is
      rw [is, Option.some.inj h]
    · cases h
  exact ⟨role, by simp only [SourcePt.inside, role]⟩

private theorem returning {prm : RowParams} {f : SourceFn} {fn : String} {pos : SPos} {b : ActId} :
    (memberReturn prm f fn pos b).phase ≠ 0 := by
  unfold memberReturn
  dsimp only
  split <;> decide

private theorem advance (inputs : CalleeRows.Inputs c ty) (early : j < t)
    (reach : Reaches c env (Machine.start c) (ms j)) (step : stepBy c env (ms j) st.id = some (ms (j + 1)))
    (head : rowFrame? (ms j) (.strand st.id) = some g) (look : (ms j).strand? st.id = some st)
    (good : c.code.Good g.point) {u : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (exec : execRow st.reach (Code.rowAt c g.point g.act) (ms j).store [] = .ok u evs ctl) :
    StandingFrames.LeadsAt (Entered c env ms t) g ((ms j).counts g.origin)
      (ms j).store.acts ((ms (j + 1)).members.drop (ms j).members.length) ctl := by
  have settled := (inputs.rows (f := g) good exec).1
  cases site : c.code.siteAt g.point with
  | none =>
    cases called : g.point.callAct? with
    | some b =>
      have role := (called_role called).1
      rcases call_row inputs.accepts inputs.texts inputs.once good role exec with rfl | ⟨entry, args, f, rfl, plain, _⟩
      · exact True.intro
      · exact ⟨⟨settled.2, fun _ _ zero => absurd zero returning⟩,
          fun _ _ => apart settled.1 (bare (memberOf_plain plain))⟩
    | none =>
      have leads := nonSiteContinuations (b := c) (f := g) inputs.accepts inputs.texts inputs.once
        good site exec settled (fun p => p.callAct? = none) (fun p member inside => by
          cases is : p.callAct? with
          | none => rfl
          | some b =>
            exfalso
            rw [(called_role is).2] at inside
            simp [SourcePt.memberOf, is, called, ← inside] at member)
      cases ctl <;> first
        | exact apart settled leads
        | exact ⟨apart settled.2 leads.2, fun _ _ => apart settled.1 (bare leads.1)⟩
        | exact fun _ _ => apart settled (bare leads)
        | exact apart settled.2 leads.2
        | exact True.intro
        | exact False.elim leads
  | some x =>
    have shape : Shape c.code.base.source x g ctl := by
      change execRow st.reach (c.code.rowAt g.point g.act) _ [] = _ at exec
      simp only [SiteCode.rowAt, site] at exec
      exact own_execRow_finishes _ (siteShape _ _ x g) exec
    cases ctl <;> try exact False.elim shape
    case goto => exact apart settled shape
    case overlap entries cells next =>
      refine ⟨apart settled.2 shape.1, ?_⟩
      intro i e at_ _ _ _
      have frame : st.pending = [] ∧ st.mode = .run ∧ ∃ fs, st.frames = g :: fs := by
        simp only [rowFrame?, look, Option.bind_some] at head
        cases hp : st.pending <;> cases hm : st.mode <;> simp [hp, hm] at head
        refine ⟨rfl, rfl, ?_⟩
        cases hs : st.frames with
        | nil => simp [hs] at head
        | cons f fs =>
          simp [hs] at head
          exact ⟨fs, by rw [head]⟩
      have here : AtSite c (ms j) st g entries cells next :=
        ⟨look, frame.1, frame.2.1, frame.2.2, u, evs, exec⟩
      obtain ⟨_, _, _, running⟩ := ready step here
      exact ⟨settled.1 e (List.mem_of_getElem? at_), fun _ _ _ =>
        ⟨j, early, _, _, _, HandBackHomes.launch reach running step at_, _, _, _, here, i, e, at_, rfl, rfl⟩⟩

/-- **A running frame at the entry of a member that is a call is where its
launch put it.** -/
theorem entered (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (active : RunningFrame c env (ms t) s st g) : Entered c env ms t g.act g.point := by
  have on : ∀ j, j ≤ t → StandingFrames.On (Entered c env ms t) (ms j) := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      rw [run.1] at hy
      obtain rfl := List.mem_singleton.mp hy
      refine StandingFrames.at_run rfl fun h mem => ?_
      obtain rfl := List.mem_singleton.mp mem
      have settle := siteCode_rowsSettle (c := c) inputs.accepts inputs.formed
        (sitesFollow_of_formed inputs.formed) inputs.texts inputs.once
      exact apart settle.entry (bare (memberOf_plain c.code.entry_caller))
    | succ j ih =>
      intro early
      have reach := run.started (Nat.le_of_succ_le early)
      obtain ⟨src, step⟩ := run.2 j early
      have live : (ms (j + 1)).ended = none := by
        cases h : (ms (j + 1)).ended with
        | none => rfl
        | some v =>
          have same := reaches_from_ended (run.reaches early (Nat.le_refl t)) (by simp [h])
          have no := active.2.1
          rw [same, h] at no
          cases no
      refine (StandingFrames.stepAtFrame (K' := Entered c env ms t) reach step (ih (Nat.le_of_succ_le early))
        (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) ?_).resolve_left (fun bad => bad live)
      intro f head _ old id isStrand y lookup u evs ctl exec
      subst src
      have eq := StepWalk.found_id lookup
      subst id
      exact advance inputs early reach step head lookup old.1 exec
  obtain ⟨_, _, look, _, mode, fs, frames⟩ := active
  apply on t (Nat.le_refl _) st (List.mem_of_find?_eq_some look) g
  rw [Strand.facing, mode, frames]
  exact List.mem_cons_self

/-! ## The references -/

private theorem before (run : RunTo c env ms t) (early : j < t) : RunTo c env ms j :=
  ⟨run.1, fun i lt => run.2 i (Nat.lt_trans lt early)⟩

private theorem live_frame (active : RunningFrame c env (ms t) s st g) : g.act ∈ (ms t).store.acts := by
  obtain ⟨reach, _, look, _, _, fs, frames⟩ := active
  exact frameActivationsExist _ _ c env _ s st reach look g (by rw [frames]; exact List.mem_cons_self)

/-- **A running member's own binding holds the reference to each binding outside
it, in the activation that has the binding.** -/
theorem outer_slot (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t) (rows : RowsClear c env ms t)
    (active : RunningFrame c env (ms t) s st g)
    (names : ∀ f ∈ c.code.base.source.fns, FnNamesOf InputOperands.Unplaced f) {w : MemberAt}
    (inside : g.point.inside = some w) {x : String} {d : ActId} (outer : (x, d) ∈ w.outer) :
    (ms t).store.root? (.binding g.act ("%arg." ++ x)) = some (.ref (Place.binding d x)) := by
  obtain ⟨j, early, _, _, h, begins, _, entries, cells, next, site, i, e, index, named, within⟩ :=
    ((HandBackHomes.running inputs run active).2 w inside).2.1
  have fresh := InputOperands.saved_apart inputs (before run early) begins.running names
  obtain ⟨_, _, _, installed⟩ := batch begins site
  have all := HandBackHomes.ordinaryInput site installed index within outer fun arg mem => fresh arg mem x
  dsimp only at all
  rw [← named] at all
  obtain ⟨_, _, bound, _⟩ := all
  exact (slot_bound run rows early (live_frame active) begins site index named x).trans bound

/-- **At its entry a member that is a call has the reference to each binding its
operands are written with.** -/
theorem call_slot (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t) (rows : RowsClear c env ms t)
    (active : RunningFrame c env (ms t) s st g)
    (names : ∀ f ∈ c.code.base.source.fns, FnNamesOf InputOperands.Unplaced f) {b : ActId}
    (called : g.point.callAct? = some b) (first : g.point.phase = 0) {f : SourceFn} {pi : PosInfo}
    (fn : c.code.base.source.fn? g.point.fn = some f) (info : posInfo f g.point.pos = some pi) {x : String}
    (listed : ("%arg." ++ x, Held.ref (Place.binding b x)) ∈ memberBindings b pi) :
    (ms t).store.root? (.binding g.act ("%arg." ++ x)) = some (.ref (Place.binding b x)) := by
  obtain ⟨j, early, _, _, h, begins, entries, cells, next, site, i, e, index, named, point⟩ :=
    (entered inputs run active).2 b called first
  have fresh := InputOperands.saved_apart inputs (before run early) begins.running names
  rw [← point] at called fn info
  obtain ⟨z, found, kind⟩ := HandBackHomes.entryRole site index
  have form : z.form = .run := by
    rcases kind with ⟨form, _⟩ | ⟨w, inside⟩
    · exact form
    · rw [(called_role called).2] at inside
      cases inside
  obtain ⟨inRange, atIndex⟩ := List.getElem?_eq_some_iff.mp index
  obtain ⟨_, f', pi', fn', info', _, owner, entry, args⟩ :=
    WrapperInput.arguments (caller := b) site found form inRange (by rw [atIndex]; exact called)
  rw [atIndex] at args entry
  rw [entry] at fn info
  obtain rfl := Option.some.inj (fn'.symm.trans fn)
  obtain rfl := Option.some.inj (info'.symm.trans info)
  have bound : (bindArgs {} g.act e.2).root? (.binding g.act ("%arg." ++ x)) = some (.ref (Place.binding b x)) := by
    rw [args, ← owner]
    refine Launch.bindSuffix {} g.act [] _ _ _ (List.mem_append_left _ listed) ?_
    intro arg mem key
    rcases List.mem_append.mp mem with own | captured
    · unfold memberBindings at own
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp own
      have same : y = x := (String.append_right_inj "%arg.").mp key
      rw [same]
    · exact (fresh arg captured x key).elim
  exact (slot_bound run rows early (live_frame active) begins site index named x).trans bound

/-- The statement or loop body that a running member is, and the frame that
launched it. -/
theorem madeMember (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (active : RunningFrame c env (ms t) s st g) {w : MemberAt} (inside : g.point.inside = some w) :
    ∃ j < t, ∃ z y h, RunningFrame c env (ms j) z y h ∧ ∃ x, c.code.siteAt h.point = some x ∧
      ∃ f, c.code.base.source.fn? x.fn = some f ∧
        ((x.form = .run ∧ ∃ p ∈ x.positions, ∃ pi, posInfo f p = some pi ∧
          w = runMember x.fn f h.point.inside h.act p pi (h.point.refs.map (·.1))) ∨
        (x.form ≠ .run ∧ ∃ pi, posInfo f x.first = some pi ∧
          w = loopMember x.fn f h.point.inside h.act x.first pi (h.point.refs.map (·.1)))) := by
  obtain ⟨j, early, z, y, h, begins, _, entries, cells, next, site, i, e, index, _, within⟩ :=
    ((HandBackHomes.running inputs run active).2 w inside).2.1
  obtain ⟨x, found, f, fn, made⟩ := siteMade site
  exact ⟨j, early, z, y, h, begins.running, x, found, f, fn, made e (List.mem_of_getElem? index) w within⟩

#print axioms outer_slot
#print axioms call_slot
#print axioms madeMember

end Kernel.CallProof.InputLinks
