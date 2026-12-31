module

public import Whitefoot.CallProof.HandBackVisit
public import Whitefoot.CalleeRoles
public import Whitefoot.SourceNames
public import Whitefoot.DescribeProof.LoopRows
public import Whitefoot.ReadBodies.Launches
public import Whitefoot.ConcurrencyProof.StandingFrames
public import Whitefoot.CallProof.MemberStart
public import Whitefoot.Determinism
public import Whitefoot.OpStatements

/-! The binding maps a launch installs refer to the starter or to a
home the starter already had. Follow both maps, since a nested launch
copies the home map while a return uses the outer map. -/

@[expose] public section


namespace Kernel.CallProof.HandBackHomes

open DescribeProof.MemberStacks RowReasons SourceJoins EndOf ReadyArrivalsProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {t j : Nat}
  {ty : SourceTyping} {g : Frame SourcePt} {a : ActId} {q : SourcePt}

/-- The names in scope where a member's launch stands: a statement's own
point, or the header of the loop whose body the region is. -/
def LaunchScope (f : SourceFn) (region : SPos) (outside : List String) : Prop :=
  (∃ pi, posInfo f region = some pi ∧ outside = pi.here) ∨
    ∃ q pi, region = q ++ [0] ∧ posInfo f q = some pi ∧ outside = pi.header

/-- Source of the names installed at a run or iteration. The iteration
uses the full header here even though its outer map omits the counter. -/
def Bound (src : Source) (w : MemberAt) : Prop :=
  ∃ f outside, src.fn? w.fn = some f ∧ w.bound = boundRefs f w.region outside ∧ LaunchScope f w.region outside

/-- Retain the installing turn for this activation, including an
ordered sibling waiting below the currently executing member. A name
this member hands back goes to its home at that launch. -/
def Initial (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (t : Nat) (a : ActId) (w : MemberAt) : Prop :=
  ∃ j < t, ∃ s st g, BeginsAt c env (ms j) s st g (ms (j+1)) a ∧
    (∀ key, w.owner a key ≠ a → PlainName key →
      w.owner a key = homeIn g.point.inside g.act key ∧
      ∀ v, (ms (j+1)).store.root? (.binding a key) = some v → ∃ z, v.sel? = some z) ∧
    ∃ entries cells next, AtSite c (ms j) st g entries cells next ∧
      ∃ (i : Nat) (e : SourcePt × Launch.Args), entries[i]? = some e ∧
        a = (g.origin ++ [((ms j).counts g.origin).started + i], 0) ∧ e.1.inside = some w

private theorem selectedArg {pt : SourcePt} {w : MemberAt} {key : String} {v : Held}
    (mem : (key, v) ∈ w.inputs ++ pt.refs) : ∃ z, v.sel? = some z := by
  rcases List.mem_append.mp mem with input | capture
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp input
    rw [← (Prod.mk.inj eq).2]
    exact ⟨_, rfl⟩
  · unfold SourcePt.refs at capture
    split at capture
    · have targets : v.targets.isSome = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp capture).2).1).1
      cases v with
      | owned => cases targets
      | ref | range => exact ⟨_, rfl⟩
    · cases capture

private theorem installedArg {args : Launch.Args} {key : String} {v : Held}
    (get : (bindArgs {} a args).root? (.binding a key) = some v) :
    (key, v) ∈ args := by
  let put := fun (s : Store) (arg : String × Held) => s.setRoot (.binding a arg.1) (some arg.2)
  have aux : ∀ xs : Launch.Args, ∀ u : Store,
      (xs.foldl put u).root? (.binding a key) = some v →
      u.root? (.binding a key) = some v ∨ (key, v) ∈ xs := by
    intro xs
    induction xs with
    | nil => exact fun _ h => .inl h
    | cons arg xs ih =>
      intro u h
      rcases ih (put u arg) h with here | later
      · unfold put at here
        by_cases same : key = arg.1
        · rw [same, Store.root?_setRoot_same] at here
          exact .inr (List.mem_cons.mpr (.inl (Prod.ext same (Option.some.inj here).symm)))
        · rw [Store.root?_setRoot_ne _ _ _ _ (fun eq => same (Root.binding.inj eq).2)] at here
          exact .inl here
      · exact .inr (List.mem_cons_of_mem _ later)
  exact (aux args (({} : Store).beginActivation a) get).resolve_left (by intro h; cases h)

private theorem outer_mem {names : List String} {w : MemberAt} {key : String}
    (out : w.outer = outerNames g.point.inside g.act names) (other : w.owner a key ≠ a) :
    key ∈ names := by
  unfold MemberAt.owner at other
  rw [out] at other
  clear out
  induction names with
  | nil => exact (other rfl).elim
  | cons x xs ih =>
    by_cases eq : key = x
    · exact List.mem_cons.mpr (.inl eq)
    simp only [outerNames, List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at other
    exact List.mem_cons_of_mem _ (ih other)

private theorem outer_home {names : List String} {w : MemberAt} {key : String}
    (out : w.outer = outerNames g.point.inside g.act names) (other : w.owner a key ≠ a) :
    w.owner a key = homeIn g.point.inside g.act key := by
  unfold MemberAt.owner at other ⊢
  rw [out] at other ⊢
  clear out
  induction names with
  | nil => exact (other rfl).elim
  | cons x xs ih =>
    by_cases eq : key = x
    · subst x
      simp [outerNames, homeIn]
    simp only [outerNames, List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at other ⊢
    exact ih other

def Homes (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (t : Nat)
    (a : ActId) (q : SourcePt) : Prop :=
  c.code.Good q ∧ ∀ w, q.inside = some w → Bound c.code.base.source w ∧ Initial c env ms t a w ∧ ∀ key,
    HandBackPath c env ms t (w.home a key) a ∧ HandBackPath c env ms t (w.owner a key) a

private theorem plain (good : c.code.Good q) (bare : q.memberOf = none) : Homes c env ms t a q := by
  refine ⟨good, ?_⟩
  intro w inside
  unfold SourcePt.memberOf at bare
  rw [inside] at bare
  cases act : q.callAct? <;> simp [act] at bare

private theorem inherited (h : Homes c env ms t g.act g.point) (key : String) :
    HandBackPath c env ms t (homeIn g.point.inside g.act key) g.act := by
  cases inside : g.point.inside with
  | none => exact .self
  | some w => exact ((h.2 w inside).2.2 key).1

/-- A launch installs exactly the maps formed from the current homes.
The scope of the loop body can omit its private counter. -/
def From (src : Source) (g : Frame SourcePt) (q : SourcePt) (args : Launch.Args) : Prop :=
  ∀ w, q.inside = some w → Bound src w ∧ ∃ outer seen,
    w.outer = outerNames g.point.inside g.act outer ∧
    w.seen = seenNames g.point.inside g.act seen ∧
    (∃ prior, args = prior ++ (w.inputs ++ g.point.refs)) ∧
    ∀ key ∈ outer, ∀ v, (key, v) ∈ args → ∃ z, v.sel? = some z

private theorem child (h : Homes c env ms t g.act g.point) (good : c.code.Good q)
    {args : Launch.Args} (from_ : From c.code.base.source g q args)
    (installed : ∀ key, PlainName key → (ms (j+1)).store.root? (.binding a key) =
      (bindArgs {} a args).root? (.binding a key)) {s st entries cells next}
    (begins : BeginsAt c env (ms j) s st g (ms (j+1)) a)
    (site : AtSite c (ms j) st g entries cells next) (early : j < t)
    {i : Nat} {e : SourcePt × Launch.Args} (index : entries[i]? = some e)
    (named : a = (g.origin ++ [((ms j).counts g.origin).started + i], 0)) (point : e.1 = q) :
    Homes c env ms t a q := by
  refine ⟨good, ?_⟩
  intro w inside
  obtain ⟨bound, outer, seen, out, view, _, selected⟩ := from_ w inside
  refine ⟨bound, ⟨j, early, _, _, _, begins, ?_, _, _, _, site, _, _, index, named,
    (congrArg SourcePt.inside point).trans inside⟩, ?_⟩
  · intro key other plainName
    refine ⟨outer_home out other, fun v get => ?_⟩
    exact selected key (outer_mem (g := g) out other) v (installedArg ((installed key plainName).symm.trans get))
  intro key
  have lookup (names : List String) :
      HandBackPath c env ms t ((seenNames g.point.inside g.act names).lookup key |>.getD a) a := by
    cases found : (seenNames g.point.inside g.act names).lookup key with
    | none => exact .self
    | some d =>
      obtain ⟨pair, mem, eq⟩ := SourceNames.lookup_mem found
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp mem
      subst d
      exact .launch (inherited h n) begins site early
  constructor
  · unfold MemberAt.home
    rw [view]
    split
    · exact .self
    · exact lookup seen
  · unfold MemberAt.owner
    rw [out]
    exact lookup outer

def SiteControl (src : Source) (g : Frame SourcePt) (site : SourceSite) : Control SourcePt → Prop
  | .goto next => next.inside = g.point.inside
  | .overlap entries _ next => next.inside = g.point.inside ∧ ∀ e ∈ entries,
      ((site.form = .run ∧ e.1.caller = some (.call g.act)) ∨ ∃ w, e.1.inside = some w) ∧
      From src g e.1 e.2
  | _ => False

private theorem siteControl (prm : RowParams) (src : Source) (s : SourceSite) (g : Frame SourcePt) :
    RowFinishes (SiteControl src g s) (siteRow prm src s g.point g.act) := by
  have back : ∀ q : SourcePt, q.caller = none → (backTo g.point.inside q).inside = g.point.inside :=
    fun _ h => (back_inside _ h).1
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
    refine .finish _ ⟨back _ rfl, ?_⟩
    intro e he
    obtain ⟨p, _, at_⟩ := SourceCopies.mapM_ok_mem ok e he
    unfold siteMember at at_
    split at at_
    · cases at_
    rename_i pi info
    split at at_
    · cases at_
    split at at_
    · cases at_
    split at at_
    · cases at_
      refine ⟨.inl ⟨runForm, rfl⟩, ?_⟩
      intro w inside
      cases inside
    · cases at_
      refine ⟨.inr ⟨_, next_inside _ _⟩, ?_⟩
      intro w inside
      rw [next_inside] at inside
      cases inside
      exact ⟨⟨body, pi.here, fn, rfl, .inl ⟨pi, info, rfl⟩⟩, pi.here, namesOutside body p pi.here, rfl, rfl, ⟨[], rfl⟩,
        fun _ _ _ mem => selectedArg (pt := g.point) mem⟩
  · split
    · rename_i info _ _
      refine .finish _ ⟨back _ rfl, ?_⟩
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      refine ⟨.inr ⟨_, next_inside _ _⟩, ?_⟩
      intro w inside
      rw [next_inside] at inside
      cases inside
      unfold loopMember
      refine ⟨⟨body, _, fn, rfl, .inr ⟨_, _, rfl, info, rfl⟩⟩, _, _, rfl, rfl, ⟨[_], rfl⟩, ?_⟩
      intro key outside v mem
      rcases List.mem_cons.mp mem with eq | rest
      · exact ((bne_iff_ne.mp (List.mem_filter.mp outside).2) (Prod.mk.inj eq).1).elim
      · exact selectedArg (pt := g.point) rest
    · exact .outside _

/-- Decide the entry role from the row that launched this member.
Only a special call entry forces the site to be a run of statements. -/
theorem entryRole {m : Machine SourcePt} {st : Strand SourcePt}
    {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    {i : Nat} {entry : SourcePt × Launch.Args}
    (site : AtSite c m st g entries cells next) (index : entries[i]? = some entry) :
    ∃ s, c.code.siteAt g.point = some s ∧
      ((s.form = .run ∧ entry.1.caller = some (.call g.act)) ∨ ∃ w, entry.1.inside = some w) := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, found, _⟩ := SiteCode.launch_row (c := c.code) row
  have control : SiteControl c.code.base.source g s (.overlap entries cells next) := by
    change execRow st.reach (c.code.rowAt g.point g.act) _ [] = _ at row
    simp only [SiteCode.rowAt, found] at row
    exact own_execRow_finishes _ (siteControl _ _ s g) row
  exact ⟨s, found, (control.2 entry (List.mem_of_getElem? index)).1⟩

#print axioms entryRole

/-- An ordinary member reads through the home named by its starter.
The starter may itself be a member. Retain the argument list and its
index for both launch schedules. Captures need only avoid this slot. -/
theorem ordinaryInput {m n : Machine SourcePt} {st : Strand SourcePt}
    {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    {taken : Bool} {extra : Launch.Args} {store : Store} {i : Nat}
    {entry : SourcePt × Launch.Args} {w : MemberAt} {name : String} {d : ActId}
    (site : AtSite c m st g entries cells next)
    (batch : Launch.Installed m n g.origin taken entries extra store)
    (index : entries[i]? = some entry) (inside : entry.1.inside = some w)
    (outer : (name, d) ∈ w.outer)
    (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name) :
    let child := (g.origin ++ [(m.counts g.origin).started + i], 0)
    let slot := Root.binding child ("%arg." ++ name)
    d = homeIn g.point.inside g.act name ∧ w.owner child name = d ∧
    (bindArgs {} child entry.2).root? slot = some (.ref (Place.binding d name)) ∧
    n.store.root? slot = some (.ref (Place.binding d name)) := by
  intro child slot
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, found, _⟩ := SiteCode.launch_row (c := c.code) row
  have control : SiteControl c.code.base.source g s (.overlap entries cells next) := by
    change execRow st.reach (c.code.rowAt g.point g.act) _ [] = _ at row
    simp only [SiteCode.rowAt, found] at row
    exact own_execRow_finishes _ (siteControl _ _ s g) row
  obtain ⟨_, names, _, table, _, ⟨prior, args⟩, _⟩ :=
    (control.2 entry (List.mem_of_getElem? index)).2 w inside
  have home : ∀ x b, (x, b) ∈ w.outer → x ∈ names ∧ b = homeIn g.point.inside g.act x := by
    intro x b mem
    rw [table] at mem
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨hk, rfl⟩
  obtain ⟨mem, atHome⟩ := home name d outer
  have bound : (bindArgs {} child entry.2).root? slot = some (.ref (Place.binding d name)) := by
    rw [args]
    refine Launch.bindSuffix _ _ _ _ _ _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(name, d), outer, rfl⟩)) ?_
    intro arg ha key
    rcases List.mem_append.mp ha with input | captured
    · obtain ⟨⟨x, b⟩, hx, rfl⟩ := List.mem_map.mp input
      have same : x = name := (String.append_right_inj "%arg.").mp key
      subst x
      have eq := (home name b hx).2.trans atHome.symm
      subst b
      rfl
    · exact (fresh arg captured key).elim
  have plainName := plainName_append (w := "%arg.") (by decide +kernel) (by decide +kernel) name
  exact ⟨atHome, (DescribeProof.Loop.outer_owner (own := child) table mem).trans atHome.symm,
    bound, ((batch.entry i entry index).2.2.2 _ plainName).trans bound⟩

#print axioms ordinaryInput

private theorem launch {st : Strand SourcePt} {fs : List (Frame SourcePt)}
    {store evs entries cells next}
    (reach : Reaches c env (Machine.start c) (ms j))
    (ready : Launch.Running c env (ms j) st g fs store evs (.overlap entries cells next))
    (step : stepBy c env (ms j) st.id = some (ms (j+1)))
    {i e} (index : entries[i]? = some e) :
    BeginsAt c env (ms j) st.id st g (ms (j+1))
      (g.origin ++ [((ms j).counts g.origin).started + i], 0) := by
  have ok := Launch.reachedValid reach
  have looked := ready.lookup
  have begun : ∃ y ∈ (ms (j+1)).strands, ∃ f ∈ y.frames,
      f.act = (g.origin ++ [((ms j).counts g.origin).started + i], 0) := by
    cases choice : env.overlap g.origin ((ms j).counts g.origin).sites with
    | true =>
      have left := Launch.takenExact ready choice step
      have found := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some looked)).1 index
      exact ⟨_, List.mem_of_find?_eq_some found, _, List.mem_singleton.mpr rfl, rfl⟩
    | false =>
      have found := (Launch.orderedLaunch ok ready choice step).2
      refine ⟨_, List.mem_of_find?_eq_some found, _, List.mem_append_left _
        (List.mem_of_getElem? (Launch.columnAt (Launch.childFrame g.origin) _ index)), rfl⟩
  obtain ⟨live, here, _, _, pend, mode, top, _⟩ := ready
  refine ⟨⟨reach, live, here, pend, mode, fs, top⟩, step, ?_, begun⟩
  intro z hz f hf eq
  have al := frame_allocated reach hz (mem_framed.mpr ⟨f, hf, eq⟩)
  have used := al.2 g.origin (((ms j).counts g.origin).started + i) (List.prefix_refl _)
  omega

private theorem advance (inputs : CalleeRows.Inputs c ty) (early : j < t)
    (reach : Reaches c env (Machine.start c) (ms j))
    {st : Strand SourcePt} (step : stepBy c env (ms j) st.id = some (ms (j+1)))
    (head : rowFrame? (ms j) (.strand st.id) = some g)
    (look : (ms j).strand? st.id = some st) (old : Homes c env ms t g.act g.point)
    {u evs ctl} (exec : execRow st.reach (Code.rowAt c g.point g.act) (ms j).store [] = .ok u evs ctl) :
    StandingFrames.LeadsAt (Homes c env ms t) g ((ms j).counts g.origin)
      (ms j).store.acts ((ms (j+1)).members.drop (ms j).members.length) ctl := by
  have settled := (inputs.rows (f := g) old.1 exec).1
  have carry : ∀ p : SourcePt, c.code.Good p → p.inside = g.point.inside →
      Homes c env ms t g.act p :=
    fun _ good same => ⟨good, fun w h => old.2 w (same.symm.trans h)⟩
  cases site : c.code.siteAt g.point with
  | none =>
    have leads := nonSiteContinues (b := c) (f := g) inputs.accepts inputs.texts inputs.once
      old.1 site exec settled (F := fun p => p.inside = g.point.inside) (fun _ _ h => h)
    cases ctl <;> first
      | exact carry _ settled leads
      | exact ⟨carry _ settled.2 leads.2, fun _ _ => plain settled.1 leads.1⟩
      | exact fun _ _ => plain settled leads
      | exact carry _ settled.2 leads.2
      | exact True.intro
      | exact False.elim leads
  | some s =>
    have shape : SiteControl c.code.base.source g s ctl := by
      change execRow st.reach (c.code.rowAt g.point g.act) _ [] = _ at exec
      simp only [SiteCode.rowAt, site] at exec
      exact own_execRow_finishes _ (siteControl _ _ s g) exec
    cases ctl <;> try exact False.elim shape
    case goto => exact carry _ settled shape
    case overlap entries cells next =>
      refine ⟨carry _ settled.2 shape.1, ?_⟩
      intro i e at_ _ _ _
      obtain ⟨_, _, raw⟩ := stepBy_next step
      obtain ⟨live, ⟨st', here, active⟩, room⟩ := stepStrand_next_shape raw
      obtain rfl := Option.some.inj (look.symm.trans here)
      have frame : st.pending = [] ∧ st.mode = .run ∧ ∃ fs, st.frames = g :: fs := by
        simp only [rowFrame?, look, Option.bind_some] at head
        cases hp : st.pending <;> cases hm : st.mode <;> simp [hp, hm] at head
        refine ⟨rfl, rfl, ?_⟩
        cases hs : st.frames with
        | nil => simp [hs] at head
        | cons f fs =>
          simp [hs] at head
          exact ⟨fs, by rw [head]⟩
      obtain ⟨pend, mode, fs, top⟩ := frame
      have ready : Launch.Running c env (ms j) st g fs u evs (.overlap entries cells next) :=
        ⟨live, look, active, room, pend, mode, top, exec⟩
      have mem := List.mem_of_getElem? at_
      have installed : ∃ taken extra, Launch.Installed (ms j) (ms (j+1)) g.origin taken entries extra u := by
        have ok := Launch.reachedValid reach
        cases choice : env.overlap g.origin ((ms j).counts g.origin).sites with
        | false => exact ⟨_, _, (Launch.orderedLaunch ok ready choice step).1⟩
        | true =>
          have left := Launch.takenExact ready choice step
          have parent := left.parentAt (List.mem_of_find?_eq_some look) rfl
          exact ⟨_, _, (Launch.takenLaunch ok ready choice step parent rfl).1⟩
      obtain ⟨_, _, batch⟩ := installed
      exact child old (settled.1 e mem) (shape.2 e mem).2
        (fun key h => (batch.entry i e at_).2.2.2 key h) (launch reach ready step at_)
        ⟨look, pend, mode, ⟨fs, top⟩, u, evs, exec⟩ early at_ rfl rfl

theorem running (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    {s st} (active : RunningFrame c env (ms t) s st g) : Homes c env ms t g.act g.point := by
  have on : ∀ j, j ≤ t → StandingFrames.On (Homes c env ms t) (ms j) := by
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
      exact plain settle.entry (memberOf_plain c.code.entry_caller)
    | succ j ih =>
      intro early
      have reach := run.started (Nat.le_of_succ_le early)
      obtain ⟨src, step⟩ := run.2 j early
      have live : (ms (j+1)).ended = none := by
        cases h : (ms (j+1)).ended with
        | none => rfl
        | some v =>
          have same := reaches_from_ended (run.reaches early (Nat.le_refl t)) (by simp [h])
          have no := active.2.1
          rw [same, h] at no
          cases no
      refine (StandingFrames.stepAtFrame (K' := Homes c env ms t) reach step (ih (Nat.le_of_succ_le early))
        (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) ?_).resolve_left (fun bad => bad live)
      intro f head _ old id isStrand y lookup u evs ctl exec
      subst src
      have eq := StepWalk.found_id lookup
      subst id
      exact advance inputs early reach step head lookup old exec
  obtain ⟨_, _, look, _, mode, fs, frames⟩ := active
  apply on t (Nat.le_refl _) st (List.mem_of_find?_eq_some look) g
  rw [Strand.facing, mode, frames]
  exact List.mem_cons_self

/-- The home of a name at a running frame, whichever schedule its next
step takes for the members it launches. -/
theorem startHome (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    {s st} (active : RunningFrame c env (ms t) s st g) (name : String) :
    HandBackPath c env ms t (homeIn g.point.inside g.act name) g.act :=
  inherited (running inputs run active) name

#print axioms startHome

/-- An input can belong to an ancestor of the starter. The same
prefix that gives the home also fixes the activation stored in both
lookups. Substituting the starter succeeds exactly at its own homes. -/
theorem installedHome {st : Strand SourcePt} {y : StrandId} {k : MemberKey}
    {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    {w : MemberAt} {name : String} {d : ActId}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (L : MemberLaunch c env ms t j st g entries cells next y k)
    (inside : (entries[k.index]'L.index).1.inside = some w)
    (outer : (name, d) ∈ w.outer)
    (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name) :
    let slot := Root.binding (y, 0) ("%arg." ++ name)
    HandBackPath c env ms j d g.act ∧ w.owner (y, 0) name = d ∧
    (bindArgs {} (y, 0) (entries[k.index]'L.index).2).root? slot = some (.ref (Place.binding d name)) ∧
    (ms (j+1)).store.root? slot = some (.ref (Place.binding d name)) ∧
    ((ms (j+1)).store.root? slot = some (.ref (Place.binding g.act name)) ↔ d = g.act) := by
  intro slot
  have saved := ordinaryInput L.site L.installed (List.getElem?_eq_getElem L.index) inside outer fresh
  rw [← L.id] at saved
  obtain ⟨home, owner, bound, get⟩ := saved
  have h := running inputs (run.before (Nat.le_of_lt L.begins.lt)) L.begins.begins.running
  refine ⟨home.symm ▸ inherited h name, owner, bound, get, ?_⟩
  change (ms (j+1)).store.root? slot = some (.ref (Place.binding d name)) at get
  rw [get]
  simp [Place.binding]

#print axioms installedHome

/-- Supply the placement and receiver fields of the call proof's
member producer from the actual frame. Only the role and phase of a
nonempty return need to be identified by the source reading. -/
theorem members {T : Type} {r : Realization T SourcePt}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (identify : ∀ s st fr name owner names store events n a now,
      HandBackAt c r env ms t n s st fr name owner names store events a now →
      ∃ w : MemberAt, fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase) :
    ∀ s st fr name owner names store events n a now,
      HandBackAt c r env ms t n s st fr name owner names store events a now →
      ∃ w : MemberAt, fr.point.caller = some (.member w) ∧ c.code.hasMember w = true ∧
        fr.point.phase = memberReturnPhase ∧
        ∀ key ∈ w.bound, (Place.binding fr.act key).outsideCopies = true →
          ∀ d, w.outer.lookup key = some d → HandBackPath c env ms t d fr.act := by
  intro s st fr name owner names store events n a now h
  obtain ⟨w, role, phase⟩ := identify _ _ _ _ _ _ _ _ _ _ _ h
  have homes := running inputs run h.running
  have inside : fr.point.inside = some w := by simp [SourcePt.inside, role]
  have placed := homes.1.placed
  simp only [SiteCode.Placed, role] at placed
  refine ⟨w, role, placed, phase, ?_⟩
  intro key _ _ d lookup
  have path := ((homes.2 w inside).2.2 key).2
  simpa only [MemberAt.owner, lookup, Option.getD_some] using path

#print axioms members

/-- Recover the source region and the owner of this physical write.
No equality of the two owner functions outside the row is needed. -/
theorem receiverInitial {T : Type} {r : Realization T SourcePt} {n : Nat}
    {s : StrandId} {x d : ActId} {access : Access} {key : String}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (identify : ∀ s st fr name owner names store events n a now,
      HandBackAt c r env ms t n s st fr name owner names store events a now →
      ∃ w : MemberAt, fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase)
    (back : PassedHandBack c r env ms t n s x access)
    (dest : access.place = Place.binding d key) :
    ∃ st fr w f outside, RunningFrame c env (ms t) s st fr ∧ fr.act = x ∧
      fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase ∧
      c.code.hasMember w = true ∧ c.code.base.source.fn? w.fn = some f ∧
      w.bound = boundRefs f w.region outside ∧ LaunchScope f w.region outside ∧ key ∈ w.bound ∧
      w.owner x key = d ∧ PlainName key ∧ Initial c env ms t x w := by
  obtain ⟨st, fr, name, owner, names, store, events, now, h, rfl,
    k, mem, _, _, _, physical⟩ := back
  obtain ⟨w, role, phase⟩ := identify _ _ _ _ _ _ _ _ _ _ _ h
  have homes := running inputs run h.running
  have inside : fr.point.inside = some w := by simp [SourcePt.inside, role]
  obtain ⟨f, outer, fn, bound, scope⟩ := (homes.2 w inside).1
  have placed := homes.1.placed
  simp only [SiteCode.Placed, role] at placed
  have row := DescribeProof.Loop.returnRow (c := c.code) role placed phase fr.act
  obtain ⟨listed, same⟩ := handBack_owner_eq (h.shape.symm.trans row) k mem
  obtain ⟨target, keys⟩ := Root.binding.inj (congrArg Place.root (physical.symm.trans dest))
  subst key
  refine ⟨st, fr, w, f, outer, h.running, rfl, role, phase, placed, fn, bound, scope,
    (List.mem_filter.mp listed).1, same.symm.trans target, ?_, (homes.2 w inside).2.1⟩
  simpa [Place.outsideCopies, Place.binding, PlainName] using (List.mem_filter.mp listed).2

#print axioms receiverInitial

/-- Recover the source region and the owner of this physical write.
No equality of the two owner functions outside the row is needed. -/
theorem receiver {T : Type} {r : Realization T SourcePt} {n : Nat}
    {s : StrandId} {x d : ActId} {access : Access} {key : String}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (identify : ∀ s st fr name owner names store events n a now,
      HandBackAt c r env ms t n s st fr name owner names store events a now →
      ∃ w : MemberAt, fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase)
    (back : PassedHandBack c r env ms t n s x access)
    (dest : access.place = Place.binding d key) :
    ∃ st fr w f outside, RunningFrame c env (ms t) s st fr ∧ fr.act = x ∧
      fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase ∧
      c.code.hasMember w = true ∧ c.code.base.source.fn? w.fn = some f ∧
      w.bound = boundRefs f w.region outside ∧ key ∈ w.bound ∧ w.owner x key = d := by
  obtain ⟨st, fr, w, f, outside, active, act, role, phase, placed, fn, bound, _, mem, same, _⟩ :=
    receiverInitial inputs run identify back dest
  exact ⟨st, fr, w, f, outside, active, act, role, phase, placed, fn, bound, mem, same⟩

#print axioms receiver

/-- Only the marked points actually reached by this run need to agree
with the source layout. The wrapper's return row has no names. -/
theorem identifyEnd {T : Type} {r : Realization T SourcePt}
    {s st fr name owner names store events n a now}
    (ends : ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name)
    (h : HandBackAt c r env ms t n s st fr name owner names store events a now) :
    ∃ w : MemberAt, fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase := by
  have marked := ends s st fr name h.running h.marked
  unfold SiteCode.memberEnd at marked
  cases role : fr.point.caller with
  | none => simp [role] at marked
  | some who =>
    cases who with
    | launch _ _ _ => simp [role] at marked
    | call caller =>
      simp only [role] at marked
      split at marked
      · rename_i yes
        obtain ⟨held, ret⟩ := Bool.and_eq_true_iff.mp yes
        have site : c.code.siteAt fr.point = none := by
          unfold SiteCode.siteAt
          apply List.find?_eq_none.mpr
          intro entry _
          cases entry.form <;> simp [role]
        have empty : Code.rowAt c fr.point fr.act =
            Row.handBackEach fr.act (fun _ => fr.act) [] := by
          change c.code.rowAt fr.point fr.act = _
          simp only [SiteCode.rowAt, site, role, held, ret, ↓reduceIte, Row.handBackEach]
        obtain ⟨key, mem, _⟩ := h.visit
        have impossible := (handBack_owner_eq (h.shape.symm.trans empty) key mem).1
        cases impossible
      · cases marked
    | member w =>
      simp only [role] at marked
      split at marked
      · rename_i yes
        exact ⟨w, rfl, beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).2⟩
      · cases marked

#print axioms identifyEnd

theorem sources {T : Type} {r : Realization T SourcePt}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (ends : ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name) :
    HandBackSources c r env ms t := by
  intro s st fr name owner names store evs n a now h
  have homes := running inputs run h.running
  obtain ⟨w, role, phase⟩ := identifyEnd ends h
  have inside : fr.point.inside = some w := by simp [SourcePt.inside, role]
  have placed := homes.1.placed
  simp only [SiteCode.Placed, role] at placed
  exact h.source (DescribeProof.Loop.returnRow (c := c.code) role placed phase fr.act)
    (fun key _ => ((homes.2 w inside).2.2 key).2)

#print axioms running
#print axioms sources

end Kernel.CallProof.HandBackHomes
