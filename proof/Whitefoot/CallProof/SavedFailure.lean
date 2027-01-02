module

public import Whitefoot.CallProof.Forwarding
public import Whitefoot.ConcurrencyProof.HandleTurns
public import Whitefoot.ConcurrencyProof.HostTermination
public import Whitefoot.ConcurrencyProof.StepsPass
public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.Walk
public import Whitefoot.OwnProofs.Exits

@[expose] public section


namespace Kernel.CallProof

open StrandOrigins (heldOf everyone)

variable {C P : Type} [Code C P] {c : C} {env : Env}
variable {m n : Machine P} {s : StrandId} {x y : Strand P} {q : Place}

/-- The queue may release places apart from the saved binding and finish
object lifetimes that deliver no value. -/
def ReleaseApart (q : Place) : Pending → Prop
  | .release p _ => p.overlaps q = false
  | .endOfLife _ none => True
  | _ => False

private theorem inFrame {f : Frame P} (mem : f ∈ x.frames) : f.act ∈ heldOf x.frames x.pending :=
  List.mem_append_left _ (List.mem_map_of_mem mem)

private theorem remainsLive {a : ActId} {name : String} (root : q.root = .binding a name)
    (reach : Reaches c env (Machine.start c) m) {src : StepSource}
    (step : stepAt c env m src = some n) (here : m.strand? s = some x) (there : n.strand? s = some y)
    (old : a ∈ heldOf x.frames x.pending) (new : a ∈ heldOf y.frames y.pending) :
    (match q.root with
      | .binding act _ => act ∈ m.store.acts ↔ act ∈ n.store.acts
      | _ => True) := by
  rw [root]
  exact ⟨fun _ => (everyone (reach.tail step) _ _ there).live a new,
    fun _ => (everyone reach _ _ here).live a old⟩

private theorem logApart (log : JoinWrites.Log (fun p => p.overlaps q = false) m.trace n.trace) :
    (stepEvents m n).all (fun e => match e.kind with | .access a => !a.place.overlaps q | _ => true) = true := by
  apply List.all_eq_true.mpr
  intro e he
  have good := log.events he
  cases kind : e.kind <;> simp_all [JoinWrites.Checks]

/-- An owed step preserves the separation of the remaining queue and appends
only accesses apart from the saved result. -/
private theorem releaseApart_step {a : ActId} {name : String} {job : Pending} {rest : List Pending}
    (root : q.root = .binding a name) (step : stepBy c env m s = some n)
    (here : m.strand? s = some x) (queue : x.pending = job :: rest)
    (head : ReleaseApart q job) (tail : ∀ k ∈ rest, ReleaseApart q k) :
    ∃ y, n.strand? s = some y ∧ y.frames = x.frames ∧
      (∀ k ∈ y.pending, ReleaseApart q k) ∧ JoinWrites.Log (fun p => p.overlaps q = false) m.trace n.trace := by
  have sid := ReplaySteps.foundId here
  cases job with
  | release p walk =>
    obtain ⟨raw, pending, effects, release, rfl⟩ := ConsumeKeeps.release_step_shape step here queue
    obtain ⟨log, strands, added⟩ := JoinWrites.releaseLog (W := fun p => p.overlaps q = false) release head
    let y := { x with steps := x.steps + 1, pending := pending ++ rest }
    have there : (commit (raw.setStrand y) effects).strand? s = some y := by
      rw [ReplaySteps.commit_strand]
      exact ReplaySteps.found here sid (by rw [Strands.setStrand_strands, strands])
    refine ⟨y, there, rfl, fun k hk => ?_, log⟩
    rcases List.mem_append.mp hk with added' | old
    · obtain ⟨o, rfl⟩ := added k added'
      trivial
    · exact tail k old
  | endOfLife o receiver =>
    cases receiver with
    | some p => exact head.elim
    | none =>
      obtain ⟨raw, pending, life, rfl⟩ := ConsumeKeeps.endOfLife_step_shape step here queue
      obtain ⟨log, strands, ob, walk, _, rfl⟩ := JoinWrites.lifeLog (W := fun p => p.overlaps q = false) life
      let y := { x with steps := x.steps + 1, pending := Pending.release ⟨ob.kind.root o, []⟩ walk :: rest }
      have there : (commit (raw.setStrand y) []).strand? s = some y := by
        rw [ReplaySteps.commit_strand]
        exact ReplaySteps.found here sid (by rw [Strands.setStrand_strands, strands])
      refine ⟨y, there, rfl, fun k hk => ?_, log⟩
      rcases List.mem_cons.mp hk with added | old
      · subst k
        exact ov_overlaps_of_root (by rw [root]; cases ob.kind <;> simp [ObjKind.root])
      · exact tail k old
  | drop => exact head.elim

/-- The forwarding activation is still present after a step of its cleanup,
and no event of that step accesses the saved binding. -/
private theorem ownCleanup {f : Frame P} {name : String} {job : Pending} {rest : List Pending}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m (.strand s) = some n) (here : m.strand? s = some x)
    (frame : f ∈ x.frames) (queue : x.pending = job :: rest) (apart : ∀ k ∈ x.pending, ReleaseApart q k) :
    LeavesResultAlone q m (.strand s) n ∧
      ∃ y, n.strand? s = some y ∧ y.frames = x.frames ∧ ∀ k ∈ y.pending, ReleaseApart q k := by
  rw [queue] at apart
  obtain ⟨y, there, same, kept, log⟩ := releaseApart_step root step here queue
    (apart job List.mem_cons_self) (fun k hk => apart k (List.mem_cons_of_mem _ hk))
  have frame' : f ∈ y.frames := by rw [same]; exact frame
  exact ⟨⟨logApart log, remainsLive root reach step here there (inFrame frame) (inFrame frame')⟩,
    y, there, same, kept⟩

private theorem belowCompleted {t : StrandId} {z : Strand P} (log : StrandTrace.Log m)
    (here : m.strand? s = some x) (there : m.strand? t = some z) (ne : t ≠ s)
    (joins : ∀ i w, m.strand? i = some w → w.member = true → x.mode.joins i = false)
    (under : StrandOrder.Under m s t) : z.completed = true := by
  rcases under.child with same | ⟨i, w, found, member, starter, below⟩
  · exact absurd same ne
  obtain ⟨_, _, start⟩ := log.begun i w found (log.apart found member).2.1
  rcases start.span member with ⟨⟨parent, look, _, _, joined⟩, _⟩ | ⟨done, _⟩
  · rw [starter, here] at look
    cases look
    exact Bool.noConfusion ((joins i w found member).symm.trans joined)
  · exact MemberBeside.doneBelow log below found done z there

/-- While running cleanup or joining whole-statement starts, the forwarding
strand has no active member below it. The event-name theorem then excludes
even reads of its binding by an independently stepping source. -/
theorem otherAccessesApart {f : Frame P} {name : String} {src : StepSource}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (live : src ≠ .terminate) (ne : src.concerns ≠ s)
    (here : m.strand? s = some x) (frame : f ∈ x.frames)
    (joins : ∀ i w, m.strand? i = some w → w.member = true → x.mode.joins i = false)
    (values : StartArgsAreValues c) (rows : RowsStayLocalIn c env m) (rows' : RowsStayLocalIn c env n) :
    LeavesResultAlone q m src n := by
  obtain ⟨z, _, mv⟩ := StrandTrace.moves reach step live
  have active := mv.adds.active _ _ rfl mv.before
  have kept := StepAfter.sameRecord reach step here ne.symm
  have held := inFrame frame
  have fact := everyone reach s x here
  have running : x.completed = false := by
    cases done : x.completed with
    | false => rfl
    | true => rw [fact.done done] at held; cases held
  have log := StrandTrace.logged reach
  have sides := MemberBeside.sides log here running mv.before active
    (fun under => Bool.noConfusion ((belowCompleted log here mv.before ne joins under).symm.trans active))
    (fun under => ne.symm (MemberBeside.noneBelow reach step live under here running))
  let two : ForeignNames.Two c env m s src.concerns x z :=
    ⟨reach, rows, ne.symm, sides, here, mv.before, running, active⟩
  let stepping : ForeignNames.Stepping c env m src.concerns z src m n :=
    ⟨reach, mv.before, ForeignNames.joinsDone reach step live mv.before, .refl m,
      reach, rfl, rfl, step, live, rows'⟩
  refine ⟨List.all_eq_true.mpr ?_, remainsLive root reach step here kept held held⟩
  intro e he
  cases kind : e.kind <;> try rfl
  rename_i a
  have cannot := stepping.foreign two values he (.inl (.of_owner (fact.owner f.act held))) (name := name)
  cases overlap : a.place.overlaps q with
  | false => simp [overlap]
  | true =>
    exact (cannot (StepsPass.names_access kind ((StepsPass.overlap_root overlap).trans root))).elim

private theorem terminationApart (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m .terminate = some n) :
    LeavesResultAlone q m .terminate n := by
  have store := (HandleSteps.terminated step).2
  refine ⟨List.all_eq_true.mpr ?_, ?_⟩
  · obtain ⟨status, trace, _⟩ := HostTermination.terminated_of reach step
    intro e he
    unfold stepEvents at he
    rw [trace, ← Array.length_toList, List.drop_left] at he
    obtain rfl := List.mem_singleton.mp he
    rfl
  · rw [store]
    cases q.root <;> simp

/-- A finite execution either stays in a phase or has a first step that
leaves it, with the remaining execution from the same interleaving. -/
theorem returnPathOrFirst {holds : Machine P → StepSource → Machine P → Prop}
    {sources : List StepSource} (path : Confluence.Path (stepAt c env) m sources n) :
    OnReturnPath c env m sources n holds ∨
      ∃ pre src post u v, sources = pre ++ src :: post ∧
        Confluence.Path (stepAt c env) m pre u ∧ OnReturnPath c env m pre u holds ∧
        stepAt c env u src = some v ∧ ¬ holds u src v ∧ Confluence.Path (stepAt c env) v post n := by
  have extend {a b d : Machine P} {label : StepSource} {tail : List StepSource}
      (first : stepAt c env a label = some b) (ok : holds a label b)
      (rest : OnReturnPath c env b tail d holds) : OnReturnPath c env a (label :: tail) d holds := by
    intro pre src post u v eq before step after
    cases pre with
    | nil =>
      cases before
      have same : label = src := (List.cons.inj eq).1
      subst src
      cases Option.some.inj (first.symm.trans step)
      exact ok
    | cons lead pre =>
      have parts := List.cons.inj eq
      have same := parts.1
      have labels := parts.2
      subst lead
      obtain ⟨middle, first', prior⟩ := before.uncons
      cases Option.some.inj (first.symm.trans first')
      exact rest pre src post u v labels prior step after
  induction path with
  | nil a =>
    left
    intro pre src post u v eq
    cases pre <;> cases eq
  | cons a b d src tail first rest ih =>
    by_cases ok : holds a src b
    · rcases ih with all | ⟨pre, next, post, u, v, eq, prior, all, step, fails, suffix⟩
      · exact .inl (extend first ok all)
      · exact .inr ⟨src :: pre, next, post, u, v, congrArg (List.cons src) eq,
          .cons a b u src pre first prior, extend first ok all, step, fails, suffix⟩
    · have noSteps : OnReturnPath c env a [] a holds := by
        intro pre label post u v eq
        cases pre <;> cases eq
      exact .inr ⟨[], src, tail, a, b, rfl, .nil a, noSteps, first, ok, rest⟩

def SinkQueueApart (s : StrandId) (q : Place) (m : Machine P) : Prop :=
  ∀ x, m.strand? s = some x → ∀ k ∈ x.pending, ReleaseApart q k

private theorem cleanupStep {st : Strand P} {fr : Frame P} {sink : P} {name : String} {src : StepSource}
    (root : q.root = .binding fr.act name) (reach : Reaches c env (Machine.start c) m)
    (atSink : AtSink s st fr sink m) (queue : SinkQueueApart s q m)
    (step : stepAt c env m src = some n) (before : BeforeReturnRow s m src n)
    (values : StartArgsAreValues c) (rows : RowsStayLocalIn c env m) (rows' : RowsStayLocalIn c env n) :
    LeavesResultAlone q m src n ∧ AtSink s st fr sink n ∧ SinkQueueApart s q n := by
  have next := (sink_step reach atSink step before).2
  obtain ⟨x, here, run, _, frames, _⟩ := atSink
  let f := { fr with point := sink }
  have fm : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  have root' : q.root = .binding f.act name := root
  have stays (there : n.strand? s = some x) : SinkQueueApart s q n := by
    intro y hy
    rw [Option.some.inj (hy.symm.trans there)]
    exact queue x here
  by_cases own : src = .strand s
  · subst own
    have due := before rfl
    rw [here] at due
    cases pending : x.pending with
    | nil => simp [pending] at due
    | cons job rest =>
      obtain ⟨alone, y, there, _, kept⟩ := ownCleanup root' reach step here fm pending (queue x here)
      refine ⟨alone, next, fun z hz => ?_⟩
      obtain rfl := Option.some.inj (hz.symm.trans there)
      exact kept
  have there := other_step reach step here run own
  refine ⟨?_, next, stays there⟩
  by_cases ended : src = .terminate
  · subst ended
    exact terminationApart reach step
  have ne : src.concerns ≠ s := by
    intro eq
    cases src with
    | strand t => exact own (congrArg StepSource.strand eq)
    | host t =>
      change t = s at eq
      subst t
      obtain ⟨z, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, mode⟩ := StepQueue.host_shape step
      obtain rfl := Option.some.inj (here.symm.trans h)
      rw [run] at mode
      cases mode
    | terminate => exact ended rfl
  exact otherAccessesApart root' reach step ended ne here fm (fun i _ _ _ => by rw [run]; rfl) values rows rows'

/-- A saved binding at the return sink is untouched while the forwarding
strand performs the exit's cleanup. The locality and start-argument
obligations are those of the existing concurrency proof. -/
theorem resultUntouchedAtSink {st : Strand P} {fr : Frame P} {sink : P} {name : String}
    {sources : List StepSource} (root : q.root = .binding fr.act name)
    (reach : Reaches c env (Machine.start c) m) (atSink : AtSink s st fr sink m)
    (releases : ∀ x, m.strand? s = some x → ∀ p walk, .release p walk ∈ x.pending → p.overlaps q = false)
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (before : OnReturnPath c env m sources n (BeforeReturnRow s)) :
    ResultUntouched c env m sources n q := by
  have initial : SinkQueueApart s q m := by
    obtain ⟨x, here, _, _, _, jobs⟩ := atSink
    intro y hy k hk
    obtain rfl := Option.some.inj (hy.symm.trans here)
    rcases jobs k hk with ⟨p, walk, rfl⟩ | ⟨o, rfl⟩
    · exact releases y hy p walk hk
    · trivial
  let inv := fun u => Reaches c env (Machine.start c) u ∧ AtSink s st fr sink u ∧ SinkQueueApart s q u
  have advances {u u' : Machine P} {src : StepSource} (h : inv u)
      (step : stepAt c env u src = some u') (before' : BeforeReturnRow s u src u') :=
    cleanupStep root h.1 h.2.1 h.2.2 step before' values (rows u h.1) (rows u' (h.1.tail step))
  intro pre src post u u' eq past step future
  subst eq
  have h : inv u := along (Inv := inv) (fun _ _ _ h step before' =>
    ⟨h.1.tail step, (advances h step before').2⟩) past (on_prefix before step future) ⟨reach, atSink, initial⟩
  exact (advances h step (before pre src post u u' rfl past step future)).1

#print axioms resultUntouchedAtSink

/-- The reached sink takes the original failure after its own queued releases
and any intervening sources, whenever its ordinary return step is taken. -/
theorem savedFailureReturnedAtSink {st : Strand P} {fr : Frame P} {sink : P} {name : String}
    {T : Type} {copy : T → Bool} {ty : T} {v : Owned} {place : Place} {sources : List StepSource}
    (root : (st.reached place).root = .binding fr.act name)
    (reach : Reaches c env (Machine.start c) m) (atSink : AtSink s st fr sink m)
    (stored : m.store.get? (st.reached place) = some (.owned v))
    (takes : TakesToReturn copy [(place, ty)] [] (Code.rowAt c sink fr.act))
    (releases : ∀ x, m.strand? s = some x → ∀ p walk,
      .release p walk ∈ x.pending → p.overlaps (st.reached place) = false)
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (path : Confluence.Path (stepAt c env) m sources n)
    (before : OnReturnPath c env m sources n (BeforeReturnRow s)) :
    n.store.get? (st.reached place) = some (.owned v) ∧
    ∀ x, n.strand? s = some x → x.pending = [] → ∀ after, stepAt c env n (.strand s) = some after →
      (∃ store events, execRow x.reach (Code.rowAt c sink fr.act) n.store [] = .ok store events (.ret [v])) ∧
      CallerReceives st fr v after := by
  obtain ⟨_, x, here, _, _, _, _, keeps⟩ := failure_at_sink reach atSink stored takes sources n path before
  obtain ⟨held, returns⟩ := keeps (resultUntouchedAtSink root reach atSink releases values rows before)
  refine ⟨held, fun y hy pending after step => ?_⟩
  rw [Option.some.inj (hy.symm.trans here)] at pending ⊢
  exact returns after pending step

#print axioms savedFailureReturnedAtSink

/-- Completing a join without result destinations or reduction cells keeps
the saved binding. Its events announce joins and end the children's scopes. -/
private theorem joinApart {f : Frame P} {fs : List (Frame P)} {name : String} {ids : List StrandId} {next : P}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m (.strand s) = some n) (here : m.strand? s = some x)
    (frames : x.frames = f :: fs) (empty : x.pending = []) (mode : x.mode = .joining ids [] next)
    (noResult : ∀ i ∈ ids, (m.strand? i).map (·.resultTo) = some none) :
    LeavesResultAlone q m (.strand s) n ∧
      ∃ y, n.strand? s = some y ∧ y.frames = { f with point := next } :: fs ∧
        y.mode = .run ∧ y.reach = x.reach ∧ y.pending = [] := by
  obtain ⟨raw, effects, taken⟩ := stepBy_next (step : stepBy c env m s = some n)
  obtain ⟨hend, ⟨z, hz, active⟩, room⟩ := stepStrand_next_shape taken
  cases Option.some.inj (hz.symm.trans here)
  have strands := ReplaySteps.joining_strands hend here active room empty mode taken
  let y := ({ x with steps := x.steps + 1, mode := .run } : Strand P).goto next
  have sid := ReplaySteps.foundId here
  have there : n.strand? s = some y := by
    rw [ReplaySteps.commitOf step taken, ReplaySteps.commit_strand]
    exact ReplaySteps.found here (by rw [StepWalk.goto_id]; exact sid) strands
  have atNext : y.frames = { f with point := next } :: fs := by simp [y, Strand.goto, frames]
  have nextMem : f.act ∈ heldOf y.frames y.pending :=
    inFrame (f := { f with point := next }) (by rw [atNext]; exact List.mem_cons_self)
  have initialMem : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  refine ⟨⟨?_, remainsLive root reach step here there (inFrame initialMem) nextMem⟩,
    y, there, atNext, ?_, ?_, ?_⟩
  · have committed := ReplaySteps.commitOf step taken
    simp only [stepStrand, hend, here, active, room, empty, mode, Bool.false_eq_true,
      ↓reduceIte, reduceCells_nil] at taken
    split at taken
    · contradiction
    · split at taken
      · rename_i landed results
        have same := JoinWrites.resultsNone (h := results) (quietIds := fun i hi w hw => by
          have look : m.strand? i = some w := by
            unfold Machine.strand? at hw ⊢
            rw [Machine.emit_strands] at hw
            exact hw
          have kept := noResult i hi
          rw [look] at kept
          exact Option.some.inj kept)
        subst landed
        cases taken
        rw [committed]
        apply logApart
        have events := JoinWrites.Log.emit (W := fun p => p.overlaps q = false) (m := m) rfl s
          (ids.map EvKind.join) (JoinWrites.quiet (by simp))
        let joined := m.emit s (ids.map EvKind.join)
        let acts : List ActId := ids.map fun i => (i, 0)
        let ends := acts.flatMap (activationEnd joined)
        have ending : JoinWrites.Log (fun p => p.overlaps q = false) joined.trace (joined.emit s ends).trace := by
          apply JoinWrites.Log.emit rfl
          apply JoinWrites.quiet
          intro a mem
          obtain ⟨act, _, has⟩ := List.mem_flatMap.mp mem
          exact JoinWrites.endQuiet _ act a has
        exact ((events.trans ending).drops acts).setStrand y
      · contradiction
  · simp [y, Strand.goto, frames]
  · simp [y, Strand.goto, frames, Strand.reach]
  · simp [y, Strand.goto, frames, empty]

def WholeChildren (m : Machine P) (ids : List StrandId) : Prop :=
  ∀ i ∈ ids, ∃ child, m.strand? i = some child ∧ child.member = false ∧ child.resultTo = none

theorem WholeChildren.kept {ids : List StrandId} {src : StepSource}
    (children : WholeChildren m ids) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) : WholeChildren n ids := by
  intro i hi
  obtain ⟨child, here, member, noResult⟩ := children i hi
  by_cases stop : src = .terminate
  · subst stop
    exact ⟨child, (StrandOrigins.strand?_same (HandleSteps.terminated step).1 i).trans here, member, noResult⟩
  obtain ⟨child', there, same, _⟩ := (MemberBeside.keepsStep reach step stop).records i child here
  have kept := StepKeeps.resultKept reach step here
  rw [there, here] at kept
  exact ⟨child', there, same.member.trans member, (Option.some.inj kept).trans noResult⟩

private theorem waitingStep {f : Frame P} {name : String} {ids : List StrandId} {next : P} {src : StepSource}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (other : src ≠ .strand s) (here : m.strand? s = some x)
    (frame : f ∈ x.frames) (mode : x.mode = .joining ids [] next) (children : WholeChildren m ids)
    (values : StartArgsAreValues c) (rows : RowsStayLocalIn c env m) (rows' : RowsStayLocalIn c env n) :
    LeavesResultAlone q m src n ∧ n.strand? s = some x ∧ WholeChildren n ids := by
  have kept := children.kept reach step
  by_cases stop : src = .terminate
  · subst stop
    exact ⟨terminationApart reach step,
      (StrandOrigins.strand?_same (HandleSteps.terminated step).1 s).trans here, kept⟩
  have ne : src.concerns ≠ s := by
    intro eq
    cases src with
    | strand t => exact other (congrArg StepSource.strand eq)
    | host t =>
      change t = s at eq
      subst t
      obtain ⟨z, _, _, _, _, _, _, _, look, _, _, _, _, _, _, _, _, host⟩ := StepQueue.host_shape step
      obtain rfl := Option.some.inj (here.symm.trans look)
      rw [mode] at host
      cases host
    | terminate => exact stop rfl
  have noMembers (i : StrandId) (w : Strand P) (found : m.strand? i = some w) (member : w.member = true) :
      x.mode.joins i = false := by
    rw [mode]
    apply Bool.eq_false_iff.mpr
    intro joined
    obtain ⟨child, look, nonmember, _⟩ := children i (List.contains_iff_mem.mp joined)
    cases Option.some.inj (found.symm.trans look)
    exact Bool.noConfusion (member.symm.trans nonmember)
  exact ⟨otherAccessesApart root reach step stop ne here frame noMembers values rows rows',
    StepAfter.sameRecord reach step here ne.symm, kept⟩

/-- All steps before the forwarding strand completes its whole-statement
join leave its saved binding alone. If the join step occurs, it does too. -/
theorem savedFailureAcrossJoin {f : Frame P} {fs : List (Frame P)} {name : String} {ids : List StrandId} {next : P}
    {sources : List StepSource} (root : q.root = .binding f.act name)
    (reach : Reaches c env (Machine.start c) m) (here : m.strand? s = some x)
    (frames : x.frames = f :: fs) (empty : x.pending = []) (mode : x.mode = .joining ids [] next)
    (children : ∀ i ∈ ids, ∃ child, m.strand? i = some child ∧ child.member = false ∧ child.resultTo = none)
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (path : Confluence.Path (stepAt c env) m sources n) (other : ∀ src ∈ sources, src ≠ .strand s) :
    ResultUntouched c env m sources n q ∧ n.strand? s = some x ∧
      ∀ after, stepAt c env n (.strand s) = some after → LeavesResultAlone q n (.strand s) after ∧
        ∃ y, after.strand? s = some y ∧ y.frames = { f with point := next } :: fs ∧
          y.mode = .run ∧ y.reach = x.reach ∧ y.pending = [] := by
  have frame : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  let inv := fun u => Reaches c env (Machine.start c) u ∧ u.strand? s = some x ∧ WholeChildren u ids
  have before : OnReturnPath c env m sources n (fun _ src _ => src ≠ .strand s) := by
    intro pre src post _ _ eq _ _ _
    apply other src
    rw [eq]
    exact List.mem_append_right pre List.mem_cons_self
  have advance {u u' : Machine P} {src : StepSource} (h : inv u)
      (step : stepAt c env u src = some u') (other' : src ≠ .strand s) :=
    waitingStep root h.1 step other' h.2.1 frame mode h.2.2 values (rows u h.1) (rows u' (h.1.tail step))
  have persists {u : Machine P} {pastSources : List StepSource}
      (p : Confluence.Path (stepAt c env) m pastSources u)
      (excludes : OnReturnPath c env m pastSources u (fun _ src _ => src ≠ .strand s)) : inv u :=
    along (Inv := inv) (fun _ _ _ h step other' => ⟨h.1.tail step, (advance h step other').2⟩)
      p excludes ⟨reach, here, children⟩
  have h := persists path before
  refine ⟨?_, h.2.1, fun after step => ?_⟩
  · intro pre src post u u' eq past step future
    subst eq
    exact (advance (persists past (on_prefix before step future)) step (other src (List.mem_append_right _ List.mem_cons_self))).1
  · apply joinApart root h.1 step h.2.1 frames empty mode
    intro i hi
    obtain ⟨child, look, _, none_⟩ := h.2.2 i hi
    rw [look, Option.map_some, none_]

#print axioms savedFailureAcrossJoin

/-- The whole-join destination check gives a result-less child only
when the child's record is also known to exist. Preserve both facts on entry
to the waiting mode, which clears the frame's list of children. -/
theorem savedFailureJoinEntry {f : Frame P} {store : Store} {events : List RowEvent} {next : P}
    (running : RunningFrame c env m s x f) (step : stepAt c env m (.strand s) = some n)
    (row : execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events (.join next))
    (unbound : joinsTakeUnboundStarts m f (execRow x.reach (Code.rowAt c f.point f.act) m.store []) = true)
    (contexts : ∀ i ∈ f.children, ∃ child, m.strand? i = some child ∧ child.member = false) :
    ∃ y, n.strand? s = some y ∧ y.frames = { f with children := [] } :: x.frames.tail ∧
      y.mode = .joining f.children [] next ∧ y.reach = x.reach ∧ y.pending = [] ∧
      (∀ i ∈ f.children, ∃ child, n.strand? i = some child ∧ child.member = false ∧ child.resultTo = none) := by
  obtain ⟨reach, _, here, empty, run, fs, frames⟩ := running
  obtain ⟨raw, effects, control, done⟩ := ReplaySteps.rowNextOf step here empty run frames row
  let y : Strand P := { x with
    steps := x.steps + 1
    mode := .joining f.children [] next
    frames := { f with children := [] } :: fs }
  have strands : raw.strands = Strands.setL m.strands y := by
    change StrandStep.next ((ReplaySteps.rowMachine m x.id store events).setStrand y) _ = .next raw effects at control
    cases control
    rw [Strands.setStrand_strands, ReplaySteps.rowMachine_strands]
  have sid := ReplaySteps.foundId here
  have found : n.strand? s = some y := by
    rw [done, ReplaySteps.commit_strand]
    exact ReplaySteps.found here sid strands
  rw [row] at unbound
  have children : WholeChildren m f.children := by
    intro i hi
    obtain ⟨child, there, member⟩ := contexts i hi
    change (f.children.all fun i => ((m.strand? i).bind (·.resultTo)).isNone) = true at unbound
    have none_ := List.all_eq_true.mp unbound i hi
    rw [there] at none_
    exact ⟨child, there, member, Option.isNone_iff_eq_none.mp none_⟩
  refine ⟨y, found, ?_, rfl, rfl, empty, children.kept reach step⟩
  simp [y, frames]

#print axioms savedFailureJoinEntry

/-- Entering a whole join through a row with no operands preserves the
saved binding and establishes the exact child records used by the wait. -/
theorem savedFailureQuietJoinEntry {f : Frame P} {name : String} {next : P}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (row : Code.rowAt c f.point f.act = .finish (.join next))
    (unbound : joinsTakeUnboundStarts m f (execRow x.reach (Code.rowAt c f.point f.act) m.store []) = true)
    (contexts : ∀ i ∈ f.children, ∃ child, m.strand? i = some child ∧ child.member = false) :
    LeavesResultAlone q m (.strand s) n ∧
      ∃ y, n.strand? s = some y ∧ y.frames = { f with children := [] } :: x.frames.tail ∧
        y.mode = .joining f.children [] next ∧ y.reach = x.reach ∧ y.pending = [] ∧
        ∀ i ∈ f.children, ∃ child, n.strand? i = some child ∧ child.member = false ∧ child.resultTo = none := by
  have eval : execRow x.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok m.store [] (.join next) := by rw [row]; rfl
  obtain ⟨y, there, landed, mode, same, pending, children⟩ :=
    savedFailureJoinEntry running step eval unbound contexts
  obtain ⟨reach, _, here, empty, run, fs, frames⟩ := running
  obtain ⟨raw, effects, control, done⟩ := ReplaySteps.rowNextOfPlain step here empty run frames eval rfl
  refine ⟨⟨?_, remainsLive root reach step here there (inFrame (f := f) (by rw [frames]; exact List.mem_cons_self))
    (inFrame (f := { f with children := [] }) (by rw [landed]; exact List.mem_cons_self))⟩,
    y, there, landed, mode, same, pending, children⟩
  have trace : n.trace = m.trace := by
    rw [done]
    simp only [applyControl] at control
    cases control
    simp only [ScopeExit.commit_setStrand_trace, ReplaySteps.rowMachine, PlaceFrame.trace_note,
      List.map_nil, Machine.emit_nil]
  apply logApart
  rw [trace]
  exact JoinWrites.Log.refl

/-- A control edge with no operands and no pending releases moves only
the forwarding frame's point. -/
theorem savedFailureGoto {f : Frame P} {name : String} {next : P}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (row : Code.rowAt c f.point f.act = .finish (.goto next)) :
    LeavesResultAlone q m (.strand s) n ∧
      ∃ y, n.strand? s = some y ∧ y.mode = .run ∧ y.reach = x.reach ∧ y.pending = [] ∧
        y.frames = { f with point := next } :: x.frames.tail := by
  obtain ⟨reach, _, here, empty, run, fs, frames⟩ := running
  have eval : execRow x.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok m.store [] (.goto next) := by rw [row]; rfl
  obtain ⟨raw, effects, control, done⟩ := ReplaySteps.rowNextOfPlain step here empty run frames eval rfl
  let y : Strand P := { x with steps := x.steps + 1, frames := { f with point := next } :: fs }
  have strands := Strands.goto_strands control
  rw [ReplaySteps.rowMachine_strands] at strands
  have sid := ReplaySteps.foundId here
  have there : n.strand? s = some y := by
    rw [done, ReplaySteps.commit_strand]
    exact ReplaySteps.found here (by exact sid) strands
  refine ⟨⟨?_, remainsLive root reach step here there (inFrame (f := f) (by rw [frames]; exact List.mem_cons_self))
    (inFrame (f := { f with point := next }) List.mem_cons_self)⟩,
    y, there, run, rfl, empty, by rw [frames]; rfl⟩
  have trace : n.trace = m.trace := by
    rw [done]
    simp only [applyControl] at control
    cases control
    simp only [ScopeExit.commit_setStrand_trace, ReplaySteps.rowMachine, PlaceFrame.trace_note,
      List.map_nil, Machine.emit_nil]
  apply logApart
  rw [trace]
  exact JoinWrites.Log.refl

#print axioms savedFailureQuietJoinEntry
#print axioms savedFailureGoto

/-- The phase between a completed join and the sink can queue a scope's
releases without accessing the saved binding. -/
theorem savedFailureScopeExit {f : Frame P} {name : String} {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {sink : P}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (row : Code.rowAt c f.point f.act = .finish (.scopeExit ends rel sink))
    (releases : ∀ p walk, (p, walk) ∈ rel → (x.reached p).overlaps q = false) :
    LeavesResultAlone q m (.strand s) n ∧ AtSink s x f sink n ∧
      ∀ y, n.strand? s = some y → ∀ p walk, .release p walk ∈ y.pending → p.overlaps q = false := by
  obtain ⟨reach, _, here, empty, run, fs, frames⟩ := running
  have eval : execRow x.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok m.store [] (.scopeExit ends rel sink) := by rw [row]; rfl
  obtain ⟨stamp, windows, raw, effects, control, done⟩ := ReplaySteps.rowNextOfWith step here empty run frames eval
  have strands := ReplaySteps.scopeExit_exact control
  rw [ReplaySteps.stamped_strands, empty, List.nil_append, List.map_map] at strands
  let y : Strand P := { x with
    steps := x.steps + 1
    windows := windows
    frames := { f with point := sink } :: fs
    pending := rel.map fun r => Pending.release (x.reached r.1) r.2 }
  have sid := ReplaySteps.foundId here
  have there : n.strand? s = some y := by
    rw [done, ReplaySteps.commit_strand]
    exact ReplaySteps.found here sid strands
  have listed : ∀ k ∈ y.pending, ∃ r ∈ rel, Pending.release (x.reached r.1) r.2 = k :=
    fun _ hk => List.mem_map.mp hk
  have frame : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  have frame' : { f with point := sink } ∈ y.frames := List.mem_cons_self
  have live := inFrame (f := { f with point := sink }) frame'
  refine ⟨⟨?_, remainsLive root reach step here there (inFrame frame) live⟩, ?_, ?_⟩
  · apply logApart
    simp only [applyControl] at control
    split at control
    · cases control
      rw [done]
      have trace : JoinWrites.Log (fun p => p.overlaps q = false) m.trace
          (m.afterStampedRow x.id m.store [] stamp).trace := by
        rw [Machine.afterStampedRow_eq]
        refine (JoinWrites.Log.emit (m := { m with store := m.store }) rfl x.id (stamp.kinds [])
          (JoinWrites.quiet fun a mem => ?_)).claims _
        obtain ⟨_, no, _⟩ := stamp.mem.mp mem
        cases no
      change JoinWrites.Log (fun p => p.overlaps q = false) m.trace
        (if (ends.map (Root.binding f.act)).isEmpty then m.afterStampedRow x.id m.store [] stamp
         else (m.afterStampedRow x.id m.store [] stamp).emit x.id [.scopeEnd (ends.map (Root.binding f.act))]).trace
      split
      · exact trace
      · exact trace.trans (JoinWrites.Log.emit rfl _ _ (JoinWrites.quiet (by simp)))
    · cases control
  · refine ⟨y, there, run, rfl, ?_, fun k hk => ?_⟩
    · simp [y, frames]
    · obtain ⟨r, _, rfl⟩ := listed k hk
      exact .inl ⟨_, _, rfl⟩
  · intro z hz p walk hk
    cases Option.some.inj (hz.symm.trans there)
    obtain ⟨⟨p', walk'⟩, mem, eq⟩ := listed _ hk
    cases eq
    exact releases p' walk' mem

#print axioms savedFailureScopeExit

theorem keptValue {sources : List StepSource} {v : Held}
    (reach : Reaches c env (Machine.start c) m) (saved : m.store.get? q = some v)
    (path : Confluence.Path (stepAt c env) m sources n) (untouched : ResultUntouched c env m sources n q) :
    n.store.get? q = some v :=
  (along (Inv := fun u => Reaches c env (Machine.start c) u ∧ u.store.get? q = some v)
    (fun _ _ _ h step alone => ⟨h.1.tail step, (place_kept h.1 step alone).trans h.2⟩)
    path untouched ⟨reach, saved⟩).2

/-- A prefix before the forwarding strand runs its next ordinary row
preserves the place, its value and the continuation. -/
theorem savedFailureAtContinuation {f : Frame P} {name : String} {next : P} {v : Owned} {sources : List StepSource}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (atNext : AtSink s x f next m) (stored : m.store.get? q = some (.owned v))
    (releases : ∀ y, m.strand? s = some y → ∀ p walk, .release p walk ∈ y.pending → p.overlaps q = false)
    (values : StartArgsAreValues c)
    (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (path : Confluence.Path (stepAt c env) m sources n)
    (before : OnReturnPath c env m sources n (BeforeReturnRow s)) :
    ResultUntouched c env m sources n q ∧ n.store.get? q = some (.owned v) ∧ AtSink s x f next n := by
  have apart := resultUntouchedAtSink root reach atNext releases values rows before
  refine ⟨apart, keptValue reach stored path apart, ?_⟩
  exact (along (Inv := fun u => Reaches c env (Machine.start c) u ∧ AtSink s x f next u)
    (fun _ _ _ h step early => ⟨h.1.tail step, (sink_step h.1 h.2 step early).2⟩)
    path before ⟨reach, atNext⟩).2

/-- Cut an arbitrary execution before the first ordinary row at this
continuation. If that row has yet to run, the entire prefix is isolated. -/
theorem savedFailureUntilNextRow {f : Frame P} {name : String} {next : P} {v : Owned}
    {sources : List StepSource} (root : q.root = .binding f.act name)
    (reach : Reaches c env (Machine.start c) m) (atNext : AtSink s x f next m)
    (stored : m.store.get? q = some (.owned v))
    (releases : ∀ y, m.strand? s = some y → ∀ p walk, .release p walk ∈ y.pending → p.overlaps q = false)
    (values : StartArgsAreValues c)
    (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (path : Confluence.Path (stepAt c env) m sources n) :
    (ResultUntouched c env m sources n q ∧ n.store.get? q = some (.owned v) ∧ AtSink s x f next n) ∨
      ∃ pre post u w y, sources = pre ++ .strand s :: post ∧
        Confluence.Path (stepAt c env) m pre u ∧ ResultUntouched c env m pre u q ∧
        u.store.get? q = some (.owned v) ∧ AtSink s x f next u ∧ u.strand? s = some y ∧ y.pending = [] ∧
        stepAt c env u (.strand s) = some w ∧ Confluence.Path (stepAt c env) w post n := by
  rcases returnPathOrFirst (holds := BeforeReturnRow s) path with
    all | ⟨pre, src, post, u, w, labels, prior, all, step, fails, after⟩
  · exact .inl (savedFailureAtContinuation root reach atNext stored releases values rows path all)
  · have own : src = .strand s := by
      exact Classical.byContradiction (fun other => fails (fun h => (other h).elim))
    subst src
    obtain ⟨kept, held, nextAt⟩ := savedFailureAtContinuation root reach atNext stored releases values rows prior all
    obtain ⟨y, here, run, same, frames, queue⟩ := nextAt
    have empty : y.pending = [] := by
      cases h : y.pending with
      | nil => rfl
      | cons job rest =>
        exfalso
        apply fails
        intro _
        simp [here, h]
    exact .inr ⟨pre, post, u, w, y, labels, prior, kept, held,
      ⟨y, here, run, same, frames, queue⟩, here, empty, step, after⟩

#print axioms savedFailureUntilNextRow

/-- A failure saved before a whole-statement join is still its original
value when the join continues at its return row. -/
theorem savedFailureValueAfterJoin {f : Frame P} {fs : List (Frame P)} {name : String} {ids : List StrandId}
    {next : P} {sources : List StepSource} {v : Owned} {after : Machine P}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (here : m.strand? s = some x) (frames : x.frames = f :: fs) (empty : x.pending = [])
    (mode : x.mode = .joining ids [] next)
    (children : ∀ i ∈ ids, ∃ child, m.strand? i = some child ∧ child.member = false ∧ child.resultTo = none)
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (stored : m.store.get? q = some (.owned v)) (path : Confluence.Path (stepAt c env) m sources n)
    (other : ∀ src ∈ sources, src ≠ .strand s) (join : stepAt c env n (.strand s) = some after) :
    after.store.get? q = some (.owned v) ∧
      ∃ y, after.strand? s = some y ∧ y.frames = { f with point := next } :: fs ∧
        y.mode = .run ∧ y.reach = x.reach ∧ y.pending = [] := by
  obtain ⟨untouched, _, finish⟩ := savedFailureAcrossJoin root reach here frames empty mode children values rows path other
  obtain ⟨alone, y, found, landed, run, same, pending⟩ := finish after join
  have reached := reach.trans (reaches_iff_path.mpr ⟨sources, path⟩)
  exact ⟨(place_kept reached join alone).trans (keptValue reach stored path untouched),
    y, found, landed, run, same, pending⟩

#print axioms savedFailureValueAfterJoin

/-- The ordinary source row at the separated join has no operand or access
before it begins the wait. -/
theorem savedFailureJoinRow (code : SourceCodeK) (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo)
    (plain : pt.caller = none) (fn : code.source.fn? pt.fn = some f) (pos : posInfo f pt.pos = some pi)
    (phase : pt.phase = 14) (kind : pi.stmt.prod = "let_stmt") (starts : startsWhole f.body = true)
    (noMove : partMove? pi.scope pi.stmt = none) :
    Code.rowAt code pt act = .finish (.join { pt with phase := 9 }) := by
  change sourceRowOf code.params code.source posInfo pt act = _
  have stage : listStage? code.params code.source pt.fn pi.stmt pt.phase = none := by simp [listStage_eq, kind]
  simp only [sourceRowOf, sourceRowWith, plain, fn, pos, stage, statementMove_none noMove]
  simp only [stmtRow, phase, kind, show ¬ leavePhase 0 ≤ 14 from by decide, starts, ↓reduceIte] <;> simp [plain]

#print axioms savedFailureJoinRow

private theorem completesLog {objects : List ObjId} {jobs : List Pending}
    (done : completeStatement m s objects = .ok (n, jobs)) :
    JoinWrites.Log (fun p => p.overlaps q = false) m.trace n.trace ∧
      n.strands = m.strands ∧ ∀ k ∈ jobs, ∃ o, k = .endOfLife o none := by
  induction objects generalizing m n jobs with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    exact ⟨JoinWrites.Log.refl, rfl, by simp⟩
  | cons o rest ih =>
    simp only [completeStatement] at done
    split at done
    · contradiction
    · rename_i u earlier ended
      split at done
      · contradiction
      · rename_i v later tail
        cases done
        obtain ⟨log, strands, first⟩ := JoinWrites.endHandleLog (W := fun p => p.overlaps q = false) ended
        obtain ⟨laterLog, laterStrands, added⟩ := ih tail
        have completion := JoinWrites.Log.emit (W := fun p => p.overlaps q = false) (m := m) rfl s
          [.atomicEnd o] (JoinWrites.quiet (by simp))
        refine ⟨completion.trans (log.trans laterLog), laterStrands.trans (strands.trans (Machine.emit_strands _ _ _)),
          fun k hk => ?_⟩
        rcases List.mem_append.mp hk with h | h
        · obtain ⟨o', recv, eq, receiver⟩ := first k h
          rw [receiver rfl] at eq
          exact ⟨o', eq⟩
        · exact added k h

/-- The atomic statement's completion touches no saved binding and queues
only receiver-free ends of life. The forwarding frame and its redirect stay
the same while the statement's holdings end. -/
theorem savedFailureAtomicEnd {f : Frame P} {name : String} {next : P}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (row : Code.rowAt c f.point f.act = .finish (.atomicEnd next)) :
    LeavesResultAlone q m (.strand s) n ∧
      ∃ y, n.strand? s = some y ∧ AtSink s y f next n ∧ y.redirect = x.redirect ∧ y.frames.tail = x.frames.tail ∧
        ∀ k ∈ y.pending, ∃ o, k = .endOfLife o none := by
  obtain ⟨reach, _, here, empty, run, fs, frames⟩ := running
  have eval : execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok m.store [] (.atomicEnd next) := by
    rw [row]
    rfl
  obtain ⟨raw, effects, control, done⟩ := ReplaySteps.rowNextOfPlain step here empty run frames eval rfl
  simp only [applyControl] at control
  split at control
  · rename_i u jobs completion
    obtain ⟨log, strands, added⟩ := completesLog (q := q) completion
    cases control
    let y : Strand P := { x with
      steps := x.steps + 1
      holding := []
      readOnly := false
      frames := { f with point := next } :: fs
      pending := jobs ++ x.pending }
    have sid := ReplaySteps.foundId here
    have there : n.strand? s = some y := by
      rw [done, ReplaySteps.commit_strand]
      exact ReplaySteps.found here sid (by rw [Strands.setStrand_strands, strands, ReplaySteps.rowMachine_strands])
    have frame : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
    have frame' : { f with point := next } ∈ y.frames := List.mem_cons_self
    have new := inFrame (f := { f with point := next }) frame'
    have pending : ∀ k ∈ y.pending, ∃ o, k = .endOfLife o none := by
      intro k hk
      change k ∈ jobs ++ x.pending at hk
      rw [empty, List.append_nil] at hk
      exact added k hk
    refine ⟨⟨?_, remainsLive root reach step here there (inFrame frame) new⟩,
      y, there, ⟨y, there, run, rfl, by simp [y], fun k hk => .inr (pending k hk)⟩, rfl, by rw [frames]; rfl, pending⟩
    have trace : (ReplaySteps.rowMachine m x.id m.store []).trace = m.trace := by
      simp only [ReplaySteps.rowMachine, PlaceFrame.trace_note, List.map_nil, Machine.emit_nil]
    rw [trace] at log
    rw [done]
    exact logApart log
  · contradiction

#print axioms savedFailureAtomicEnd

theorem resultUntouchedCons {u : Machine P} {sources : List StepSource} {src : StepSource}
    (step : stepAt c env m src = some u) (rest : Confluence.Path (stepAt c env) u sources n) :
    ResultUntouched c env m (src :: sources) n q ↔
      LeavesResultAlone q m src u ∧ ResultUntouched c env u sources n q := by
  constructor
  · intro h
    refine ⟨h [] src sources m u rfl (.nil _) step rest, ?_⟩
    intro pre label post a b eq past advance future
    exact h (src :: pre) label post a b (by rw [eq]; rfl) (.cons _ _ _ _ _ step past) advance future
  · rintro ⟨head, tail⟩ pre label post a b eq past advance future
    cases pre with
    | nil =>
      cases past
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      rw [step] at advance
      cases advance
      exact head
    | cons first pre =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨z, next, more⟩ := past.uncons
      rw [step] at next
      cases next
      exact tail pre label post a b rfl more advance future

private theorem untouchedOne {src : StepSource} (step : stepAt c env m src = some n)
    (alone : LeavesResultAlone q m src n) : ResultUntouched c env m [src] n q := by
  refine (resultUntouchedCons step (.nil n)).2 ⟨alone, ?_⟩
  intro pre label post a b eq
  cases pre <;> cases eq

/-- Compose isolation at the split of the same execution's source list. -/
theorem resultUntouchedAppend {sources : List StepSource}
    (first : Confluence.Path (stepAt c env) m sources n) :
    ∀ {u later}, Confluence.Path (stepAt c env) n later u →
      ResultUntouched c env m sources n q → ResultUntouched c env n later u q →
      ResultUntouched c env m (sources ++ later) u q := by
  induction first with
  | nil => intro _ _ _ _ last; exact last
  | cons _ _ _ _ _ step rest ih =>
    intro u later path early last
    obtain ⟨alone, tail⟩ := (resultUntouchedCons step rest).1 early
    exact (resultUntouchedCons step (rest.append path)).2 ⟨alone, ih path tail last⟩

/-- Every initial segment of a covered execution inherits its isolation. -/
theorem resultUntouchedPrefix {early later : List StepSource} {u : Machine P}
    (rest : Confluence.Path (stepAt c env) n later u)
    (whole : ResultUntouched c env m (early ++ later) u q) :
    ResultUntouched c env m early n q := by
  intro pre src post a b eq path step tail
  exact whole pre src (post ++ later) a b (by rw [eq, List.append_assoc]; rfl)
    path step (tail.append rest)

#print axioms resultUntouchedPrefix

/-- Complete the forwarding atomic statement and follow any prefix of its
cleanup, stopping before executing the continuation's row. -/
theorem savedFailureAfterAtomicEnd {f : Frame P} {name : String} {next : P}
    {u : Machine P} {sources : List StepSource} {v : Owned}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (row : Code.rowAt c f.point f.act = .finish (.atomicEnd next))
    (stored : m.store.get? q = some (.owned v))
    (values : StartArgsAreValues c)
    (rows : ∀ a, Reaches c env (Machine.start c) a → RowsStayLocalIn c env a)
    (path : Confluence.Path (stepAt c env) n sources u)
    (before : OnReturnPath c env n sources u (BeforeReturnRow s)) :
    ResultUntouched c env m (.strand s :: sources) u q ∧ u.store.get? q = some (.owned v) := by
  obtain ⟨alone, y, there, atNext, _, _, jobs⟩ := savedFailureAtomicEnd root running step row
  have reach := running.1.tail step
  have apart := resultUntouchedAtSink root reach atNext (fun z hz p walk mem => by
    have same := Option.some.inj (hz.symm.trans there)
    subst z
    obtain ⟨_, eq⟩ := jobs _ mem
    cases eq) values rows before
  exact ⟨(resultUntouchedCons step path).2 ⟨alone, apart⟩,
    keptValue reach ((place_kept running.1 step alone).trans stored) path apart⟩

#print axioms savedFailureAfterAtomicEnd

private theorem savedFailureControlEdgeState {f : Frame P} {name : String} {next : P}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (edge : Code.rowAt c f.point f.act = .finish (.goto next) ∨
      ∃ ends rel, Code.rowAt c f.point f.act = .finish (.scopeExit ends rel next) ∧
        ∀ p walk, (p, walk) ∈ rel → (x.reached p).overlaps q = false) :
    LeavesResultAlone q m (.strand s) n ∧ AtSink s x f next n ∧
      ∀ y, n.strand? s = some y → ∀ p walk, .release p walk ∈ y.pending → p.overlaps q = false := by
  rcases edge with jump | ⟨ends, rel, exit, apart⟩
  · obtain ⟨alone, y, here, run, same, empty, frames⟩ := savedFailureGoto root running step jump
    refine ⟨alone, ⟨y, here, run, same, frames, fun k mem => ?_⟩, fun z found p walk mem => ?_⟩
    · rw [empty] at mem
      cases mem
    · cases Option.some.inj (found.symm.trans here)
      rw [empty] at mem
      cases mem
  · exact savedFailureScopeExit root running step exit apart

/-- Follow an operand-free control edge and any prefix of its ensuing
cleanup, ending before the next ordinary row. -/
theorem savedFailureAfterControlEdge {f : Frame P} {name : String} {next : P}
    {u : Machine P} {sources : List StepSource} {v : Owned}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (edge : Code.rowAt c f.point f.act = .finish (.goto next) ∨
      ∃ ends rel, Code.rowAt c f.point f.act = .finish (.scopeExit ends rel next) ∧
        ∀ p walk, (p, walk) ∈ rel → (x.reached p).overlaps q = false)
    (stored : m.store.get? q = some (.owned v)) (values : StartArgsAreValues c)
    (rows : ∀ a, Reaches c env (Machine.start c) a → RowsStayLocalIn c env a)
    (path : Confluence.Path (stepAt c env) n sources u)
    (before : OnReturnPath c env n sources u (BeforeReturnRow s)) :
    ResultUntouched c env m (.strand s :: sources) u q ∧ u.store.get? q = some (.owned v) ∧ AtSink s x f next u := by
  obtain ⟨alone, atNext, releases⟩ := savedFailureControlEdgeState root running step edge
  have reach := running.1.tail step
  obtain ⟨apart, held, here⟩ := savedFailureAtContinuation root reach atNext
    ((place_kept running.1 step alone).trans stored) releases values rows path before
  exact ⟨(resultUntouchedCons step path).2 ⟨alone, apart⟩, held, here⟩

#print axioms savedFailureAfterControlEdge

/-- A control edge and its cleanup are isolated up to the next ordinary
row, whose position is determined by the supplied execution. -/
theorem savedFailureEdgeUntilNextRow {f : Frame P} {name : String} {next : P}
    {u : Machine P} {sources : List StepSource} {v : Owned}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (edge : Code.rowAt c f.point f.act = .finish (.goto next) ∨
      ∃ ends rel, Code.rowAt c f.point f.act = .finish (.scopeExit ends rel next) ∧
        ∀ p walk, (p, walk) ∈ rel → (x.reached p).overlaps q = false)
    (stored : m.store.get? q = some (.owned v)) (values : StartArgsAreValues c)
    (rows : ∀ a, Reaches c env (Machine.start c) a → RowsStayLocalIn c env a)
    (path : Confluence.Path (stepAt c env) n sources u) :
    (ResultUntouched c env m (.strand s :: sources) u q ∧ u.store.get? q = some (.owned v)) ∨
      ∃ pre post ready after y, sources = pre ++ .strand s :: post ∧
        Confluence.Path (stepAt c env) m (.strand s :: pre) ready ∧
        ResultUntouched c env m (.strand s :: pre) ready q ∧ ready.store.get? q = some (.owned v) ∧
        AtSink s x f next ready ∧
        RunningFrame c env ready s y { f with point := next } ∧
        stepAt c env ready (.strand s) = some after ∧ Confluence.Path (stepAt c env) after post u := by
  obtain ⟨alone, atNext, releases⟩ := savedFailureControlEdgeState root running step edge
  have reach := running.1.tail step
  have held := (place_kept running.1 step alone).trans stored
  rcases savedFailureUntilNextRow root reach atNext held releases values rows path with
    ⟨kept, stored', _⟩ | ⟨pre, post, ready, after, y, labels, prior, kept, stored', atReady, here, empty, one, suffix⟩
  · exact .inl ⟨(resultUntouchedCons step path).2 ⟨alone, kept⟩, stored'⟩
  · obtain ⟨z, there, run, same, frames, queue⟩ := atReady
    cases Option.some.inj (there.symm.trans here)
    obtain ⟨_, _, raw⟩ := stepBy_next (one : stepBy c env ready s = some after)
    have readyReach := reach.trans (reaches_iff_path.mpr ⟨pre, prior⟩)
    exact .inr ⟨pre, post, ready, after, y, labels, .cons _ _ _ _ _ step prior,
      (resultUntouchedCons step prior).2 ⟨alone, kept⟩, stored',
      ⟨y, here, run, same, frames, queue⟩,
      ⟨readyReach, (stepStrand_next_shape raw).1, here, empty, run, _, frames⟩, one, suffix⟩

#print axioms savedFailureEdgeUntilNextRow

/-- After the whole-join row, a finite wait prefix keeps the value even
if there is no successful join-completion step. -/
theorem savedFailureThroughJoinEntry {f : Frame P} {name : String} {next : P}
    {u : Machine P} {sources : List StepSource} {v : Owned}
    (root : q.root = .binding f.act name) (running : RunningFrame c env m s x f)
    (step : stepAt c env m (.strand s) = some n)
    (row : Code.rowAt c f.point f.act = .finish (.join next))
    (unbound : joinsTakeUnboundStarts m f (execRow x.reach (Code.rowAt c f.point f.act) m.store []) = true)
    (contexts : ∀ i ∈ f.children, ∃ child, m.strand? i = some child ∧ child.member = false)
    (stored : m.store.get? q = some (.owned v)) (values : StartArgsAreValues c)
    (rows : ∀ a, Reaches c env (Machine.start c) a → RowsStayLocalIn c env a)
    (path : Confluence.Path (stepAt c env) n sources u)
    (other : ∀ src ∈ sources, src ≠ .strand s) :
    ResultUntouched c env m (.strand s :: sources) u q ∧ u.store.get? q = some (.owned v) := by
  obtain ⟨alone, y, here, frames, mode, _, empty, children⟩ :=
    savedFailureQuietJoinEntry root running step row unbound contexts
  have reach := running.1.tail step
  have waits := (savedFailureAcrossJoin (f := { f with children := [] }) root
    reach here frames empty mode children values rows path other).1
  exact ⟨(resultUntouchedCons step path).2 ⟨alone, waits⟩,
    keptValue reach ((place_kept running.1 step alone).trans stored) path waits⟩

#print axioms savedFailureThroughJoinEntry

/-- After a return queues its releases, the exit step and cleanup leave the
failure alone and the eventual sink row returns the saved value. -/
theorem savedFailureAfterScope {f : Frame P} {name : String} {ends : List String} {sink : P}
    {rel : List (Place × (Owned → List ObjId))} {place : Place} {v : Owned} {u : Machine P}
    {T : Type} {copy : T → Bool} {ty : T} {sources : List StepSource}
    (root : (x.reached place).root = .binding f.act name) (running : RunningFrame c env m s x f)
    (scope : stepAt c env m (.strand s) = some n)
    (row : Code.rowAt c f.point f.act = .finish (.scopeExit ends rel sink))
    (releases : ∀ p walk, (p, walk) ∈ rel → (x.reached p).overlaps (x.reached place) = false)
    (stored : m.store.get? (x.reached place) = some (.owned v))
    (takes : TakesToReturn copy [(place, ty)] [] (Code.rowAt c sink f.act))
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (path : Confluence.Path (stepAt c env) n sources u)
    (before : OnReturnPath c env n sources u (BeforeReturnRow s)) :
    ResultUntouched c env m (.strand s :: sources) u (x.reached place) ∧
      u.store.get? (x.reached place) = some (.owned v) ∧
      ∀ y, u.strand? s = some y → y.pending = [] → ∀ after, stepAt c env u (.strand s) = some after →
        (∃ store events, execRow y.reach (Code.rowAt c sink f.act) u.store [] = .ok store events (.ret [v])) ∧
        CallerReceives x f v after := by
  obtain ⟨alone, atSink, apart⟩ := savedFailureScopeExit root running scope row releases
  have reach := running.1.tail scope
  have untouched := resultUntouchedAtSink root reach atSink apart values rows before
  have held := (place_kept running.1 scope alone).trans stored
  exact ⟨(resultUntouchedCons scope path).2 ⟨alone, untouched⟩,
    savedFailureReturnedAtSink root reach atSink held takes apart values rows path before⟩

#print axioms savedFailureAfterScope

/-- The source may finish the join, interleave with other sources, and then
queue the return's releases. Every piece belongs to the same execution. -/
theorem savedFailureThroughJoinAndScope {f : Frame P} {fs : List (Frame P)} {name : String}
    {ids : List StrandId} {next sink : P} {waited ready afterScope last : Machine P}
    {waitSources beforeScope cleanup : List StepSource} {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {place : Place} {v : Owned}
    {T : Type} {copy : T → Bool} {ty : T}
    (root : (x.reached place).root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (here : m.strand? s = some x) (frames : x.frames = f :: fs) (empty : x.pending = [])
    (mode : x.mode = .joining ids [] next)
    (children : ∀ i ∈ ids, ∃ child, m.strand? i = some child ∧ child.member = false ∧ child.resultTo = none)
    (stored : m.store.get? (x.reached place) = some (.owned v))
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (wait : Confluence.Path (stepAt c env) m waitSources waited) (waitOther : ∀ src ∈ waitSources, src ≠ .strand s)
    (join : stepAt c env waited (.strand s) = some n)
    (between : Confluence.Path (stepAt c env) n beforeScope ready) (betweenOther : ∀ src ∈ beforeScope, src ≠ .strand s)
    (scope : stepAt c env ready (.strand s) = some afterScope)
    (exitRow : Code.rowAt c next f.act = .finish (.scopeExit ends rel sink))
    (releases : ∀ p walk, (p, walk) ∈ rel → (x.reached p).overlaps (x.reached place) = false)
    (takes : TakesToReturn copy [(place, ty)] [] (Code.rowAt c sink f.act))
    (drain : Confluence.Path (stepAt c env) afterScope cleanup last)
    (before : OnReturnPath c env afterScope cleanup last (BeforeReturnRow s)) :
    ResultUntouched c env m (waitSources ++ .strand s :: (beforeScope ++ .strand s :: cleanup)) last (x.reached place) ∧
      last.store.get? (x.reached place) = some (.owned v) ∧
      ∀ y, last.strand? s = some y → y.pending = [] → ∀ after, stepAt c env last (.strand s) = some after →
        (∃ store events, execRow y.reach (Code.rowAt c sink f.act) last.store [] = .ok store events (.ret [v])) ∧
        CallerReceives x f v after := by
  obtain ⟨waitAlone, _, finish⟩ := savedFailureAcrossJoin root reach here frames empty mode children values rows wait waitOther
  obtain ⟨joinAlone, z, found, landed, run, same, pending⟩ := finish n join
  let g := { f with point := next }
  have waitedReach := reach.trans (reaches_iff_path.mpr ⟨_, wait⟩)
  have joinedReach := waitedReach.tail join
  have afterJoin := (place_kept waitedReach join joinAlone).trans (keptValue reach stored wait waitAlone)
  have atNext : AtSink s z g next n := by
    refine ⟨z, found, run, rfl, ?_, fun k hk => ?_⟩
    · simp [g, landed]
    · rw [pending] at hk
      cases hk
  have beforeBetween : OnReturnPath c env n beforeScope ready (BeforeReturnRow s) := by
    intro pre src post a b eq _ _ _ own
    exact (betweenOther src (by rw [eq]; exact List.mem_append_right pre List.mem_cons_self) own).elim
  have readyAlone := resultUntouchedAtSink (q := x.reached place) (fr := g) (name := name)
    root joinedReach atNext (fun y hy p walk hk => by
      cases Option.some.inj (hy.symm.trans found)
      rw [pending] at hk
      cases hk) values rows beforeBetween
  have readyReach := joinedReach.trans (reaches_iff_path.mpr ⟨_, between⟩)
  have still : ready.strand? s = some z :=
    along (Inv := fun u => Reaches c env (Machine.start c) u ∧ u.strand? s = some z)
      (fun _ _ _ h step absent => ⟨h.1.tail step, other_step h.1 step h.2 run absent⟩) between
      (fun pre src post _ _ eq _ _ _ => betweenOther src (by rw [eq]; exact List.mem_append_right pre List.mem_cons_self))
      ⟨joinedReach, found⟩ |>.2
  obtain ⟨_, _, rawScope⟩ := stepBy_next (scope : stepBy c env ready s = some afterScope)
  have notEnded := (stepStrand_next_shape rawScope).1
  have running : RunningFrame c env ready s z g := ⟨readyReach, notEnded, still, pending, run, fs, landed⟩
  have samePlace (p : Place) : z.reached p = x.reached p := by simp only [Strand.reached, same]
  have hs : ready.store.get? (z.reached place) = some (.owned v) := by
    rw [samePlace]
    exact keptValue joinedReach afterJoin between readyAlone
  have hsRoot : (z.reached place).root = .binding g.act name := by rw [samePlace]; exact root
  obtain ⟨exitAlone, value, returns⟩ := savedFailureAfterScope hsRoot running scope exitRow
    (fun p walk mem => by rw [samePlace, samePlace]; exact releases p walk mem)
    hs takes values rows drain before
  rw [samePlace] at exitAlone value
  refine ⟨resultUntouchedAppend wait (.cons _ _ _ _ _ join (between.append (.cons _ _ _ _ _ scope drain)))
    waitAlone ((resultUntouchedCons join (between.append (.cons _ _ _ _ _ scope drain))).2
      ⟨joinAlone, resultUntouchedAppend between (.cons _ _ _ _ _ scope drain) readyAlone exitAlone⟩), value, ?_⟩
  intro y found' empty' after step
  obtain ⟨out, receives⟩ := returns y found' empty' after step
  refine ⟨out, ?_⟩
  intro d tail dest
  have tailSame : z.frames.tail = x.frames.tail := by rw [landed, frames]; rfl
  rw [← samePlace]
  exact receives d (by rwa [tailSame]) dest

#print axioms savedFailureThroughJoinAndScope

/-- When the post-join continuation takes the value directly, every step
through the join and up to that row preserves the saved failure. -/
theorem savedFailureThroughJoinToTake {f : Frame P} {fs : List (Frame P)} {name : String}
    {ids : List StrandId} {sink : P} {waited last : Machine P}
    {waitSources beforeTake : List StepSource} {place : Place} {v : Owned}
    {T : Type} {copy : T → Bool} {ty : T}
    (root : (x.reached place).root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (here : m.strand? s = some x) (frames : x.frames = f :: fs) (empty : x.pending = [])
    (mode : x.mode = .joining ids [] sink)
    (children : ∀ i ∈ ids, ∃ child, m.strand? i = some child ∧ child.member = false ∧ child.resultTo = none)
    (stored : m.store.get? (x.reached place) = some (.owned v))
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (wait : Confluence.Path (stepAt c env) m waitSources waited) (waitOther : ∀ src ∈ waitSources, src ≠ .strand s)
    (join : stepAt c env waited (.strand s) = some n)
    (path : Confluence.Path (stepAt c env) n beforeTake last)
    (before : OnReturnPath c env n beforeTake last (BeforeReturnRow s))
    (takes : TakesToReturn copy [(place, ty)] [] (Code.rowAt c sink f.act)) :
    ResultUntouched c env m (waitSources ++ .strand s :: beforeTake) last (x.reached place) ∧
      last.store.get? (x.reached place) = some (.owned v) ∧
      ∀ y, last.strand? s = some y → y.pending = [] → ∀ after, stepAt c env last (.strand s) = some after →
        (∃ store events, execRow y.reach (Code.rowAt c sink f.act) last.store [] = .ok store events (.ret [v])) ∧
        CallerReceives x f v after := by
  obtain ⟨waitAlone, _, finish⟩ := savedFailureAcrossJoin root reach here frames empty mode children values rows wait waitOther
  obtain ⟨joinAlone, z, found, landed, run, same, pending⟩ := finish n join
  have waitedReach := reach.trans (reaches_iff_path.mpr ⟨_, wait⟩)
  have joinedReach := waitedReach.tail join
  have afterJoin := (place_kept waitedReach join joinAlone).trans (keptValue reach stored wait waitAlone)
  have atSink : AtSink s x f sink n := by
    refine ⟨z, found, run, same, ?_, fun k hk => ?_⟩
    · rw [landed, frames]
      rfl
    · rw [pending] at hk
      cases hk
  have releases : ∀ y, n.strand? s = some y → ∀ p walk, .release p walk ∈ y.pending →
      p.overlaps (x.reached place) = false := by
    intro y hy p walk mem
    cases Option.some.inj (hy.symm.trans found)
    rw [pending] at mem
    cases mem
  have tailAlone := resultUntouchedAtSink root joinedReach atSink releases values rows before
  exact ⟨resultUntouchedAppend wait (.cons _ _ _ _ _ join path) waitAlone
      ((resultUntouchedCons join path).2 ⟨joinAlone, tailAlone⟩),
    savedFailureReturnedAtSink root joinedReach atSink afterJoin takes releases values rows path before⟩

#print axioms savedFailureThroughJoinToTake

/-- A prefix may stop immediately after the join or before executing its
continuation. In particular this proof needs neither a return row nor a
later successful step of the forwarding strand. -/
theorem savedFailureThroughJoinCompletion {f : Frame P} {fs : List (Frame P)} {name : String}
    {ids : List StrandId} {next : P} {waited last : Machine P} {waiting afterJoin : List StepSource} {v : Owned}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (here : m.strand? s = some x) (frames : x.frames = f :: fs) (empty : x.pending = [])
    (mode : x.mode = .joining ids [] next)
    (children : ∀ i ∈ ids, ∃ child, m.strand? i = some child ∧ child.member = false ∧ child.resultTo = none)
    (stored : m.store.get? q = some (.owned v))
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (wait : Confluence.Path (stepAt c env) m waiting waited) (other : ∀ src ∈ waiting, src ≠ .strand s)
    (join : stepAt c env waited (.strand s) = some n)
    (path : Confluence.Path (stepAt c env) n afterJoin last)
    (before : OnReturnPath c env n afterJoin last (BeforeReturnRow s)) :
    ResultUntouched c env m (waiting ++ .strand s :: afterJoin) last q ∧
      last.store.get? q = some (.owned v) ∧ AtSink s x f next last := by
  obtain ⟨waitAlone, _, finish⟩ := savedFailureAcrossJoin root reach here frames empty mode children values rows wait other
  obtain ⟨joinAlone, z, found, landed, run, same, pending⟩ := finish n join
  have waitedReach := reach.trans (reaches_iff_path.mpr ⟨_, wait⟩)
  have afterWait := (place_kept waitedReach join joinAlone).trans (keptValue reach stored wait waitAlone)
  have atNext : AtSink s x f next n := by
    refine ⟨z, found, run, same, by rw [landed, frames]; rfl, ?_⟩
    intro k mem
    rw [pending] at mem
    cases mem
  have releases : ∀ y, n.strand? s = some y → ∀ p walk, .release p walk ∈ y.pending → p.overlaps q = false := by
    intro y hy p walk mem
    cases Option.some.inj (hy.symm.trans found)
    rw [pending] at mem
    cases mem
  obtain ⟨afterAlone, held, endpoint⟩ :=
    savedFailureAtContinuation root (waitedReach.tail join) atNext afterWait releases values rows path before
  exact ⟨resultUntouchedAppend wait (.cons _ _ _ _ _ join path) waitAlone
    ((resultUntouchedCons join path).2 ⟨joinAlone, afterAlone⟩), held, endpoint⟩

#print axioms savedFailureThroughJoinCompletion

private theorem onlyOtherSources {holds : Machine P → StepSource → Machine P → Prop}
    {sources : List StepSource} (path : Confluence.Path (stepAt c env) m sources n)
    (on : OnReturnPath c env m sources n holds)
    (other : ∀ u src v, holds u src v → src ≠ .strand s) : ∀ src ∈ sources, src ≠ .strand s := by
  intro src mem
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  have whole := path
  rw [eq] at whole
  obtain ⟨u, prior, rest⟩ := Confluence.Path.split pre m n (src :: post) whole
  obtain ⟨v, step, after⟩ := rest.uncons
  exact other u src v (on pre src post u v eq prior step after)

/-- Find join completion and the first ordinary row from the execution
itself. The protected interval may end while waiting or after completion. -/
theorem savedFailureUntilJoinReturnRow {f : Frame P} {fs : List (Frame P)} {name : String}
    {ids : List StrandId} {next : P} {sources : List StepSource} {v : Owned}
    (root : q.root = .binding f.act name) (reach : Reaches c env (Machine.start c) m)
    (here : m.strand? s = some x) (frames : x.frames = f :: fs) (empty : x.pending = [])
    (mode : x.mode = .joining ids [] next)
    (children : ∀ i ∈ ids, ∃ child, m.strand? i = some child ∧ child.member = false ∧ child.resultTo = none)
    (stored : m.store.get? q = some (.owned v))
    (values : StartArgsAreValues c) (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (path : Confluence.Path (stepAt c env) m sources n) :
    (ResultUntouched c env m sources n q ∧ n.store.get? q = some (.owned v)) ∨
      ∃ pre post ready after y, sources = pre ++ .strand s :: post ∧
        Confluence.Path (stepAt c env) m pre ready ∧ ResultUntouched c env m pre ready q ∧
        ready.store.get? q = some (.owned v) ∧ RunningFrame c env ready s y { f with point := next } ∧
        y.frames.tail = fs ∧ stepAt c env ready (.strand s) = some after ∧ Confluence.Path (stepAt c env) after post n := by
  let waitingOnly : Machine P → StepSource → Machine P → Prop := fun _ src _ => src ≠ .strand s
  rcases returnPathOrFirst (holds := waitingOnly) path with
    all | ⟨waiting, src, later, waited, resumed, labels, wait, all, join, endsWait, rest⟩
  · have other := onlyOtherSources (s := s) path all (fun _ _ _ h => h)
    have untouched := (savedFailureAcrossJoin root reach here frames empty mode children values rows path other).1
    exact .inl ⟨untouched, keptValue reach stored path untouched⟩
  · have own : src = .strand s := Classical.byContradiction endsWait
    subst src
    have other := onlyOtherSources (s := s) wait all (fun _ _ _ h => h)
    rcases returnPathOrFirst (holds := BeforeReturnRow s) rest with
      all | ⟨before, src, post, ready, after, laterLabels, toReady, all, row, endsCleanup, suffix⟩
    · subst sources
      obtain ⟨untouched, held, _⟩ := savedFailureThroughJoinCompletion root reach here frames empty mode children
        stored values rows wait other join rest all
      exact .inl ⟨untouched, held⟩
    · have own : src = .strand s := Classical.byContradiction (fun different => endsCleanup (fun e => (different e).elim))
      subst src
      have prior := path_then wait join toReady
      obtain ⟨untouched, held, y, yHere, yMode, _, yFrames, _⟩ :=
        savedFailureThroughJoinCompletion root reach here frames empty mode children stored values rows wait other join toReady all
      have yEmpty : y.pending = [] := by
        cases hp : y.pending with
        | nil => rfl
        | cons job rest =>
          exfalso
          apply endsCleanup
          intro _
          simp [yHere, hp]
      have readyReach := reach.trans (reaches_iff_path.mpr ⟨_, prior⟩)
      obtain ⟨_, _, raw⟩ := stepBy_next (row : stepBy c env ready s = some after)
      exact .inr ⟨waiting ++ .strand s :: before, post, ready, after, y,
        by simp [labels, laterLabels, List.append_assoc], prior, untouched, held,
        ⟨readyReach, (stepStrand_next_shape raw).1, yHere, yEmpty, yMode, _, yFrames⟩,
        by rw [yFrames, frames]; rfl, row, suffix⟩

#print axioms savedFailureUntilJoinReturnRow

/-- Carry the saved value through atomic completion, the edge out of the
atomic statement and entry to a whole-statement wait. The wait prefix can
end while the parent is still blocked. -/
theorem savedFailureFromAtomicToWait
    {ended edgeReady edged joinReady joined last : Machine P}
    {edgeStrand joinStrand : Strand P} {f edgeFrame joinFrame : Frame P}
    {edgePoint joinPoint next : P} {name : String} {v : Owned}
    {beforeEdge beforeJoin waiting : List StepSource}
    (root : q.root = .binding f.act name)
    (running : RunningFrame c env m s x f) (stored : m.store.get? q = some (.owned v))
    (values : StartArgsAreValues c)
    (rows : ∀ a, Reaches c env (Machine.start c) a → RowsStayLocalIn c env a)
    (atomicEnd : stepAt c env m (.strand s) = some ended)
    (atomicRow : Code.rowAt c f.point f.act = .finish (.atomicEnd edgePoint))
    (afterAtomic : Confluence.Path (stepAt c env) ended beforeEdge edgeReady)
    (beforeExit : OnReturnPath c env ended beforeEdge edgeReady (BeforeReturnRow s))
    (edgeRunning : RunningFrame c env edgeReady s edgeStrand edgeFrame)
    (edgeAct : edgeFrame.act = f.act)
    (edgeStep : stepAt c env edgeReady (.strand s) = some edged)
    (edgeRow : Code.rowAt c edgeFrame.point edgeFrame.act = .finish (.goto joinPoint) ∨
      ∃ ends rel, Code.rowAt c edgeFrame.point edgeFrame.act = .finish (.scopeExit ends rel joinPoint) ∧
        ∀ p walk, (p, walk) ∈ rel → (edgeStrand.reached p).overlaps q = false)
    (afterEdge : Confluence.Path (stepAt c env) edged beforeJoin joinReady)
    (beforeStart : OnReturnPath c env edged beforeJoin joinReady (BeforeReturnRow s))
    (joinRunning : RunningFrame c env joinReady s joinStrand joinFrame)
    (joinAct : joinFrame.act = f.act)
    (joinStep : stepAt c env joinReady (.strand s) = some joined)
    (joinRow : Code.rowAt c joinFrame.point joinFrame.act = .finish (.join next))
    (unbound : joinsTakeUnboundStarts joinReady joinFrame
      (execRow joinStrand.reach (Code.rowAt c joinFrame.point joinFrame.act) joinReady.store []) = true)
    (contexts : ∀ i ∈ joinFrame.children, ∃ child, joinReady.strand? i = some child ∧ child.member = false)
    (wait : Confluence.Path (stepAt c env) joined waiting last)
    (other : ∀ src ∈ waiting, src ≠ .strand s) :
    ResultUntouched c env m ((.strand s :: beforeEdge) ++ (.strand s :: beforeJoin) ++ .strand s :: waiting) last q ∧
      last.store.get? q = some (.owned v) ∧
      ∀ {T : Type} {copy : T → Bool} {ty : T} {place : Place} {done ready afterScope finish : Machine P}
        {between cleanup : List StepSource} {ends : List String} {rel : List (Place × (Owned → List ObjId))}
        {sink : P},
        joinStrand.reached place = q →
        stepAt c env last (.strand s) = some done →
        Confluence.Path (stepAt c env) done between ready →
        (∀ src ∈ between, src ≠ .strand s) →
        stepAt c env ready (.strand s) = some afterScope →
        Code.rowAt c next joinFrame.act = .finish (.scopeExit ends rel sink) →
        (∀ p walk, (p, walk) ∈ rel → (joinStrand.reached p).overlaps q = false) →
        TakesToReturn copy [(place, ty)] [] (Code.rowAt c sink joinFrame.act) →
        Confluence.Path (stepAt c env) afterScope cleanup finish →
        OnReturnPath c env afterScope cleanup finish (BeforeReturnRow s) →
        ResultUntouched c env m
          ((.strand s :: beforeEdge) ++ (.strand s :: beforeJoin) ++ .strand s ::
            (waiting ++ .strand s :: (between ++ .strand s :: cleanup))) finish q ∧
          ∀ y, finish.strand? s = some y → y.pending = [] → ∀ after, stepAt c env finish (.strand s) = some after →
            (∃ store events, execRow y.reach (Code.rowAt c sink joinFrame.act) finish.store [] = .ok store events (.ret [v])) ∧
            CallerReceives joinStrand joinFrame v after := by
  obtain ⟨first, atEdge⟩ := savedFailureAfterAtomicEnd root running atomicEnd atomicRow stored values rows afterAtomic beforeExit
  obtain ⟨second, atJoin, _⟩ := savedFailureAfterControlEdge (by rwa [edgeAct]) edgeRunning edgeStep
    edgeRow atEdge values rows afterEdge beforeStart
  obtain ⟨third, held⟩ := savedFailureThroughJoinEntry (by rwa [joinAct]) joinRunning joinStep
    joinRow unbound contexts atJoin values rows wait other
  have p₁ := Confluence.Path.cons _ _ _ _ _ atomicEnd afterAtomic
  have p₂ := Confluence.Path.cons _ _ _ _ _ edgeStep afterEdge
  have p₃ := Confluence.Path.cons _ _ _ _ _ joinStep wait
  refine ⟨resultUntouchedAppend (p₁.append p₂) p₃ (resultUntouchedAppend p₁ p₂ first second) third, held, ?_⟩
  intro T copy ty place done ready afterScope finish between cleanup ends rel sink reached finishJoin
    middle middleOther scope exitRow releases takes drain before
  have joinRoot : q.root = .binding joinFrame.act name := by rwa [joinAct]
  obtain ⟨alone, y, found, stack, mode, same, empty, children⟩ :=
    savedFailureQuietJoinEntry joinRoot joinRunning joinStep joinRow unbound contexts
  have afterEntry := joinRunning.1.tail joinStep
  have value := (place_kept joinRunning.1 joinStep alone).trans atJoin
  have samePlace (p : Place) : y.reached p = joinStrand.reached p := by simp only [Strand.reached, same]
  have physical : y.reached place = q := (samePlace _).trans reached
  obtain ⟨tail, _, returned⟩ := savedFailureThroughJoinAndScope (f := { joinFrame with children := [] })
    (by rw [physical]; exact joinRoot) afterEntry found stack empty mode children
    (by rw [physical]; exact value) values rows wait other finishJoin middle middleOther scope exitRow
    (fun p walk mem => by rw [samePlace, physical]; exact releases p walk mem) takes drain before
  rw [physical] at tail
  let readyPath := wait.append (.cons _ _ _ _ _ finishJoin (middle.append (.cons _ _ _ _ _ scope drain)))
  have early := resultUntouchedAppend p₁ p₂ first second
  have full := resultUntouchedAppend (p₁.append p₂) (.cons _ _ _ _ _ joinStep readyPath) early
    ((resultUntouchedCons joinStep readyPath).2 ⟨alone, tail⟩)
  refine ⟨full, fun z lookup clean after step => ?_⟩
  obtain ⟨result, caller⟩ := returned z lookup clean after step
  refine ⟨result, fun d mem dest => ?_⟩
  have tailSame : y.frames.tail = joinStrand.frames.tail := by rw [stack]; rfl
  rw [← samePlace]
  exact caller d (by rwa [tailSame]) dest

#print axioms savedFailureFromAtomicToWait

end Kernel.CallProof
