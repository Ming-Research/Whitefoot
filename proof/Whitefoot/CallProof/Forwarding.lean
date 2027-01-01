module

public import Whitefoot.CallProof.NodeEnds
public import Whitefoot.CallStatements
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.StepQueue
public import Whitefoot.OwnProofs.ExitStoreSame

/-!
# The failure a forwarding construct returns

The row of a forwarding construct whose operand is a failure returns the
failure at once, or writes it to a place, queues the releases of the exit and
goes on at the return sink. From there the strand stays at the sink while its
queue empties (`AtSink`, `sink_step`), and the place keeps the failure
through steps that leave it alone (`place_kept`), so the sink's row takes it
and returns it: `ForwardedFailureReturned`.
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- What each step of a path keeps, where the step meets `holds`, holds at the
path's end. -/
theorem along {Inv : Machine P → Prop} {holds : Machine P → StepSource → Machine P → Prop}
    (keeps : ∀ u src u', Inv u → stepAt c env u src = some u' → holds u src u' → Inv u') {a n : Machine P}
    {w : List StepSource} (path : Confluence.Path (stepAt c env) a w n) :
    OnReturnPath c env a w n holds → Inv a → Inv n := by
  induction path with
  | nil m => exact fun _ inv => inv
  | cons m m' m'' s w first rest ih =>
    intro on inv
    refine ih (fun pre src post u u' e before step after => ?_)
      (keeps m s m' inv first (on [] s w m m' rfl (.nil m) first rest))
    exact on (s :: pre) src post u u' (by rw [e]; rfl) (.cons m m' u s pre first before) step after

omit [Code C P] in
/-- A path with a further step and what follows it. -/
theorem path_then {step : Machine P → StepSource → Option (Machine P)} {a u u' n : Machine P} {pre post : List StepSource}
    {src : StepSource} (before : Confluence.Path step a pre u) (one : step u src = some u')
    (after : Confluence.Path step u' post n) : Confluence.Path step a (pre ++ src :: post) n :=
  before.append (.cons u u' n src post one after)

/-- What holds of each step of a path holds of each step of its beginning. -/
theorem on_prefix {holds : Machine P → StepSource → Machine P → Prop} {a u u' n : Machine P}
    {pre post : List StepSource} {src : StepSource} (on : OnReturnPath c env a (pre ++ src :: post) n holds)
    (one : stepAt c env u src = some u') (after : Confluence.Path (stepAt c env) u' post n) :
    OnReturnPath c env a pre u holds := by
  intro before s mid v v' e start first rest
  subst e
  exact on before s (mid ++ src :: post) v v' (by simp) start first (path_then rest one after)

/-- A step of another source leaves a strand that runs rows as it is. -/
theorem other_step {u u' : Machine P} {src : StepSource} {s : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some u') (here : u.strand? s = some t)
    (run : t.mode = .run) (other : src ≠ .strand s) : u'.strand? s = some t := by
  have frame : s ≠ src.concerns → u'.strand? s = some t := by
    intro ne
    refine Classical.byContradiction fun changed => ?_
    have none_ := ((frameRecords C P c env u u' src reach step).1 s ne (by rw [here]; exact changed)).1
    rw [here] at none_
    cases none_
  cases src with
  | strand z => exact frame fun e => other (congrArg StepSource.strand e.symm)
  | host z =>
    refine frame fun e => ?_
    have e : s = z := e
    subst e
    obtain ⟨x, _, _, _, _, _, _, _, there, _, _, _, _, _, _, _, _, mode⟩ := StepQueue.host_shape step
    obtain rfl := Option.some.inj (here.symm.trans there)
    rw [run] at mode
    cases mode
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact here

omit [Code C P] in
/-- What a release or an end of life without a receiver queues. -/
theorem pending_queue {m n : Machine P} {x : Strand P} {job : Pending} {e : List Effect}
    (kind : (∃ p walk, job = .release p walk) ∨ ∃ o, job = .endOfLife o none)
    (ok : pendingStep m x job = .next n e) :
    ∃ pend, n.strands = Strands.setL m.strands { x with pending := pend ++ x.pending } ∧
      ∀ j ∈ pend, (∃ p walk, j = .release p walk) ∨ ∃ o, j = .endOfLife o none := by
  rcases kind with ⟨p, walk, rfl⟩ | ⟨o, rfl⟩
  · simp only [pendingStep] at ok
    split at ok
    · rename_i m' pend rel
      cases ok
      obtain ⟨_, same, ends⟩ := JoinWrites.releaseLog (W := fun _ => True) rel trivial
      exact ⟨pend, by rw [Strands.setStrand_strands, same], fun j mem => .inr (ends j mem)⟩
    · cases ok
  · simp only [pendingStep] at ok
    split at ok
    · rename_i m' pend life
      cases ok
      obtain ⟨_, same, ob, walk, _, rfl⟩ := JoinWrites.lifeLog (W := fun _ => True) life
      refine ⟨_, by rw [Strands.setStrand_strands, same], fun j mem => ?_⟩
      exact .inl ⟨_, _, List.mem_singleton.mp mem⟩
    · cases ok

/-- The strand is at the sink and owes only releases and the ends of life they
cause. -/
def AtSink (s : StrandId) (st : Strand P) (fr : Frame P) (sink : P) (m : Machine P) : Prop :=
  ∃ t, m.strand? s = some t ∧ t.mode = .run ∧ t.reach = st.reach ∧
    t.frames = { fr with point := sink } :: st.frames.tail ∧
    ∀ job ∈ t.pending, (∃ p walk, job = .release p walk) ∨ ∃ o, job = .endOfLife o none

/-- Before the strand's next row, a step leaves it at the sink, and one of its
own takes the head of its queue. -/
theorem sink_step {s : StrandId} {st : Strand P} {fr : Frame P} {sink : P} {u u' : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (at_ : AtSink s st fr sink u) (step : stepAt c env u src = some u')
    (before : BeforeReturnRow s u src u') : TakesPending s u src u' ∧ AtSink s st fr sink u' := by
  obtain ⟨t, here, run, same, frames, jobs⟩ := at_
  by_cases own : src = .strand s
  · subst own
    have owes := before rfl
    rw [here] at owes
    cases queue : t.pending with
    | nil => simp [queue] at owes
    | cons job rest =>
      obtain ⟨n, e, raw, done⟩ := ReplaySteps.pendingNext step here queue
      rw [queue] at jobs
      obtain ⟨pend, strands, queued⟩ := pending_queue (jobs job List.mem_cons_self) raw
      refine ⟨fun _ => ⟨t, job, rest, n, e, here, queue, raw, done⟩, ?_⟩
      have named := ReplaySteps.foundId here
      have found := ReplaySteps.found here (by exact named) strands
      refine ⟨{ t with steps := t.steps + 1, pending := pend ++ rest }, ?_, run, same, frames, fun j mem => ?_⟩
      · rw [done, ReplaySteps.commit_strand]
        exact found
      · rcases List.mem_append.mp mem with new | old
        · exact queued j new
        · exact jobs j (List.mem_cons_of_mem _ old)
  · exact ⟨fun e => absurd e own, t, other_step reach step here run own, run, same, frames, jobs⟩

/-- A step that leaves a place alone keeps what it holds. -/
theorem place_kept {q : Place} {u u' : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some u') (alone : LeavesResultAlone q u src u') :
    u'.store.get? q = u.store.get? q := by
  refine Classical.byContradiction fun changed => ?_
  rcases frameWrites C P c env u u' src q reach step changed with ⟨e, mem, a, kind, _, over⟩ | ⟨act, name, root, moved⟩
  · have apart := List.all_eq_true.mp alone.1 e mem
    simp only [kind, over] at apart
    cases apart
  · have acts := alone.2
    rw [root] at acts
    exact moved acts

omit [Code C P] in
theorem pairs_one {n y : Machine P} {s : StrandId} {holding : List ObjId} {d : Place} {v : Held}
    (ok : writePairs n s holding [(d, v)] = .ok y) : y.store.get? d = some v := by
  simp only [writePairs] at ok
  split at ok
  · rename_i written
    cases ok
    exact StateProof.get?_put_self (StoreSame.lifecycleWrite_put written)
  · cases ok

omit [Code C P] in
/-- The step that returns one value to a caller writes it to the one place the
frame names for it. -/
theorem return_receives {m n : Machine P} {st t : Strand P} {fr f : Frame P} {v : Owned} {accs : List Access}
    {eff e es : List Effect} (reach : t.reach = st.reach) (dests : f.dests = fr.dests)
    (ok : applyControl env m t f st.frames.tail (.ret [v]) accs eff = .next n e) :
    CallerReceives st fr v (commit n es) := by
  intro d callers one
  cases tail : st.frames.tail with
  | nil => exact absurd tail callers
  | cons g rest =>
    rw [tail] at ok
    obtain ⟨y, wrote, rfl, _⟩ := applyControl_ret_cons ok
    rw [dests, one] at wrote
    have wrote : writePairs _ _ _ [(t.reached d, .owned v)] = .ok y := wrote
    have place : t.reached d = st.reached d := by
      unfold Strand.reached
      rw [reach]
    rw [place] at wrote
    have got := pairs_one wrote
    exact got

omit [Code C P] in
theorem scopeExit_store {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {next : P} {accs : List Access} {eff e : List Effect}
    (ok : applyControl env m st f fs (.scopeExit ends rel next) accs eff = .next n e) : n.store = m.store := by
  simp only [applyControl] at ok
  split at ok
  · cases ok
    split
    · rfl
    · exact Machine.emit_store _ _ _
  · cases ok

omit [Code C P] in
/-- A row that takes the value of one place and returns it returns the value
the place holds. -/
theorem takes_one {T : Type} {copy : T → Bool} {q : Place} {t : T} {row : Row P} {reach : StrandReach} {s s' : Store}
    {evs : List RowEvent} {ctl : Control P} {v : Owned} (takes : TakesToReturn copy [(q, t)] [] row)
    (held : s.get? (q.redirectBy reach.redirect) = some (.owned v))
    (ran : execRow reach row s [] = .ok s' evs ctl) : ctl = .ret [v] := by
  obtain ⟨j, shape, rest⟩ := takes
  have returns : j (.owned v) = .finish (.ret [v]) := rest (.owned v)
  rcases shape with rfl | ⟨_, rfl⟩
  · simp only [execRow] at ran
    split at ran
    · rename_i x s₁ _ found _
      obtain rfl := Option.some.inj (held.symm.trans found)
      rw [returns] at ran
      have ran : (RowResult.ok _ _ (.ret [v]) : RowResult P) = .ok s' evs ctl := ran
      cases ran
      rfl
    · cases ran
  · simp only [execRow] at ran
    split at ran
    · rename_i x _ found
      obtain rfl := Option.some.inj (held.symm.trans found)
      rw [returns] at ran
      have ran : (RowResult.ok _ _ (.ret [v]) : RowResult P) = .ok s' evs ctl := ran
      cases ran
      rfl
    · cases ran

/-- From a machine at which the strand is at the sink and the place holds the
failure, the strand stays there until its queue is empty and then returns the
failure. -/
theorem failure_at_sink {T : Type} {copy : T → Bool} {ty : T} {s : StrandId} {st : Strand P} {fr : Frame P} {sink : P}
    {q : Place} {v : Owned} {m : Machine P} (reach : Reaches c env (Machine.start c) m) (at_ : AtSink s st fr sink m)
    (held : m.store.get? (st.reached q) = some (.owned v))
    (takes : TakesToReturn copy [(q, ty)] [] (Code.rowAt c sink fr.act)) :
    FailureAtSink c env m s st fr sink q v := by
  intro sources n path before
  have stays : ∀ {w : List StepSource} {u : Machine P}, Confluence.Path (stepAt c env) m w u →
      OnReturnPath c env m w u (BeforeReturnRow s) →
      Reaches c env (Machine.start c) u ∧ AtSink s st fr sink u := fun path before =>
    along (Inv := fun u => Reaches c env (Machine.start c) u ∧ AtSink s st fr sink u)
      (fun _ _ _ inv step before => ⟨inv.1.tail step, (sink_step inv.1 inv.2 step before).2⟩) path before ⟨reach, at_⟩
  refine ⟨?_, ?_⟩
  · intro pre src post u u' e start step after
    subst e
    obtain ⟨there, sunk⟩ := stays start (on_prefix before step after)
    exact (sink_step there sunk step (before pre src post u u' rfl start step after)).1
  · obtain ⟨_, t, here, run, same, frames, jobs⟩ := stays path before
    refine ⟨t, here, run, same, frames, jobs, fun alone => ?_⟩
    have kept : n.store.get? (st.reached q) = some (.owned v) :=
      (along (Inv := fun u => Reaches c env (Machine.start c) u ∧ u.store.get? (st.reached q) = some (.owned v))
        (fun _ _ _ inv step alone => ⟨inv.1.tail step, (place_kept inv.1 step alone).trans inv.2⟩) path alone
        ⟨reach, held⟩).2
    refine ⟨kept, fun after owes step => ?_⟩
    obtain ⟨store, evs, ctl, _, windows, n', e, ran, control, done⟩ := ReplaySteps.rowNextWith step here owes run frames
    have value : n.store.get? (q.redirectBy t.reach.redirect) = some (.owned v) := by
      rw [same]
      exact kept
    obtain rfl := takes_one takes value ran
    refine ⟨⟨store, evs, ran⟩, ?_⟩
    rw [done]
    exact return_receives (env := env) (accs := RowEvent.accesses evs) (t := { t with steps := t.steps + 1, windows })
      same rfl control

/-- ERR-3, FN-1, STOR-3: `ForwardedFailureReturned`. -/
theorem forwardedFailureReturned : ForwardedFailureReturned := by
  intro T K C P _ _ _ _ _ prog c r env m m₁ s st fr fn f b i mode ty ev onOk onErr w v accepted _ _ _ frame step _
    hf hb _ _ node row passes outcome
  obtain ⟨reach, _, here, owes, run, rest, frames⟩ := frame
  obtain ⟨shape, _, _, ret, fails, returns⟩ := row
  obtain ⟨middle, before, passes⟩ := passes
  have one : f.boundary.results.length = 1 := by
    have ok := (accepted_body accepted hf hb).2 i
    rw [node] at ok
    exact forwards_one ok
  have tail : st.frames.tail = rest := by rw [frames]; rfl
  obtain ⟨store, evs, ctl, stamp, windows, n, e, ran, control, done⟩ := ReplaySteps.rowNextWith step here owes run frames
  have there : Reaches c env (Machine.start c) m₁ := reach.tail step
  have dispatch : propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr (.owned w) = ret [.owned v] := by
    simp only [propagateCont, outcome]
    exact fails _
  have ran' := ran
  rw [shape, passes, dispatch] at ran'
  refine ⟨store, evs, ctl, ran, ?_⟩
  rcases returns [.owned v] one.symm with now | ⟨qs, ends, rel, sink, writes, _, _, site, takes⟩
  · have now : ret [.owned v] = .finish (.ret [v]) := now
    rw [now] at ran'
    have ran' : (RowResult.ok middle before (.ret [v]) : RowResult P) = .ok store evs ctl := ran'
    cases ran'
    refine .inl ⟨rfl, ?_⟩
    rw [done]
    exact return_receives (env := env) (accs := _) (t := { st with steps := st.steps + 1, windows }) rfl rfl (by rw [tail]; exact control)
  · match qs, writes, takes with
    | [], writes, _ => exact writes.elim
    | _ :: _ :: _, writes, _ =>
      obtain ⟨_, _, writes⟩ := writes
      exact writes.elim
    | [q], writes, takes =>
      have whole := writes
      obtain ⟨last_, first, last⟩ := writes
      have last : last_ = .finish (.scopeExit ends rel sink) := last
      rw [first, last] at ran'
      simp only [execRow] at ran'
      split at ran'
      · rename_i s₁ _ put
        cases ran'
        obtain ⟨res, results⟩ := List.length_eq_one_iff.mp one
        have strands := ReplaySteps.scopeExit_exact control
        rw [ReplaySteps.stamped_strands] at strands
        let next : Strand P := { st with
          steps := st.steps + 1
          windows := windows
          frames := { fr with point := sink } :: rest
          pending := st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map
            (fun x => Pending.release x.1 x.2) }
        have found : m₁.strand? s = some next := by
          rw [done, ReplaySteps.commit_strand]
          have named := ReplaySteps.foundId here
          exact ReplaySteps.found here (by exact named) strands
        have value : m₁.store.get? (st.reached q) = some (.owned v) := by
          rw [done]
          show n.store.get? _ = _
          rw [scopeExit_store control, ReplaySteps.stamped_store]
          exact StateProof.get?_put_self put
        have queue : next.pending = rel.map (fun x => Pending.release (st.reached x.1) x.2) := by
          show st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map (fun x => Pending.release x.1 x.2) = _
          rw [owes, List.nil_append, List.map_map]
          rfl
        have takes' : TakesToReturn (r.states f.name b.returnSink).tc.copy [(q, res)] [] (Code.rowAt c sink fr.act) := by
          rw [results] at takes
          exact takes
        refine .inr ⟨q, ends, rel, sink, next, rfl, by rw [fails]; exact whole, site, takes, value, found, queue, ?_⟩
        refine failure_at_sink there ⟨next, found, run, rfl, by rw [tail], fun job mem => ?_⟩ value takes'
        rw [queue] at mem
        obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
        exact .inl ⟨_, _, eq.symm⟩
      · cases ran'

end CallProof
end Kernel
