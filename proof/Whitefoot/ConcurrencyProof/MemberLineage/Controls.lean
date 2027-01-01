module

public import Whitefoot.ConcurrencyProof.MemberLineage.Context
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.MemberLineage.Taken

/-! # The control after a successful row -/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u v : Machine P}
  {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff : List Effect}

theorem Executing.counted (r : Executing c env last m n u st f fs ctl)
    (q : Quiet Any st.origin [] u v) (edit : Edit m st t) (counts : Counts)
    (acts : counts.acts = (u.counts f.origin).acts)
    (starts : counts.started = (u.counts f.origin).started)
    (eq : n = commit ((v.setCounts f.origin counts).setStrand t) eff) :
    Advance c env last m n st.id := by
  refine r.turn.counted (eff := eff) (r.quiet.trans q) edit counts ?_ ?_ ?_
  · rw [r.origin, q.count]; exact acts
  · rw [r.origin, q.count]; exact starts
  · rw [r.origin]; exact eq

theorem Executing.exit (b : Option WindowBoundary) {ends : List String} {rel : List (Place × (Owned → List ObjId))} {pt : P}
    (r : Executing c env last m n u st f fs (.scopeExit ends rel pt))
    (run : Yields n (applyControl env u (windowStrand (running st) fs (.scopeExit ends rel pt) b) f fs (.scopeExit ends rel pt) accs eff)) :
    Advance c env last m n st.id := by
  let releases := rel.map fun (p, walk) => (st.reached p, walk)
  let pending := releases.map fun (p, walk) => Pending.release p walk
  have safe : Queue f.origin ((f :: fs).map Frame.act) pending := by
    intro p hp
    obtain ⟨⟨q, walk⟩, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨a, w⟩, ha, eq⟩ := List.mem_map.mp hq
    cases eq
    exact (r.operands.places a (List.mem_map.mpr ⟨_, ha, rfl⟩)).redirect
      r.safe
  let gone := ends.map (Root.binding f.act)
  let w := if gone.isEmpty then u else u.emit st.id [.scopeEnd gone]
  have q : Quiet Any st.origin [] u w := by
    unfold w
    split
    · exact .refl _
    · refine .emit _ _ _ ?_
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      intro root mem
      obtain ⟨name, _, eq⟩ := List.mem_map.mp mem
      exact ⟨f.act, name, eq.symm, .inl (r.stack.head.origin.trans r.origin.symm)⟩
  simp only [applyControl] at run
  split at run
  · exact r.turn.quiet (r.quiet.trans q) ((Edit.go r.turn.ok r.frames pt safe).withWindows
      (windowStrand (running st) fs (.scopeExit ends rel pt) b).windows (r.windowOwners b)) run
  · cases run

theorem Executing.waitHost {fn : HostFn} {args : List Owned} {dest : Place}
    {writes : List Place} {pt : P} (k : Nat)
    (r : Executing c env last m n u st f fs (.host fn args true dest writes pt)) :
    Edit m st { running st with
      mode := .host k dest writes pt none, frames := { f with point := pt } :: fs } := by
  have ok := (r.go pt).sound
  refine ⟨⟨rfl, rfl, fun h => h, fun _ => rfl, rfl⟩, ok.used, ok.windowOwners, ok.result, ok.redirects, ok.within,
    ok.empty, ok.stack, by simp [running], ok.finished,
    ok.pending, ?_, by simp, by simp⟩
  intro _ _ _ _ _ eq
  cases eq
  refine ⟨?_, ?_, by simp, r.waits rfl⟩
  · change Local f.origin dest
    exact r.operands.places _ List.mem_cons_self
  · intro p hp
    change Local f.origin p
    exact r.operands.places _ (List.mem_cons_of_mem _ hp)

/-- The host-call counter advances before submission or immediate
delivery. It leaves both sources of fresh identities unchanged. -/
theorem Executing.hostStep (r : Executing c env last m n u st f fs ctl)
    (q : Quiet Any st.origin [] (u.setCounts f.origin
      { u.counts f.origin with hostCalls := (u.counts f.origin).hostCalls + 1 }) v)
    (edit : Edit m st t) (eq : n = commit (v.setStrand t) eff) :
    Advance c env last m n st.id := by
  subst n
  have pre := r.quiet.store r.turn.state.roots
  have post := q.store pre.1
  refine r.turn.ordinary edit ⟨?_, ?_, by simp⟩ (q.members.trans r.quiet.members)
    ?_ ?_ post.1 (post.2.trans pre.2) (r.quiet.trace.trans q.trace)
  · simp only [commit, Machine.setStrand, q.strands, Machine.setCounts, r.quiet.strands, List.append_nil]
  · rw [edit.same.id]; exact r.turn.present
  · intro x
    change (v.counts x).acts = _
    rw [q.count, countsSet]
    split
    · subst x; simp [r.quiet.count]
    · rw [r.quiet.count]
  · intro x
    change (v.counts x).started = _
    rw [q.count, countsSet]
    split
    · subst x; simp [r.quiet.count]
    · rw [r.quiet.count]

theorem Executing.beginAtomic {obj : ObjId} {h : Atomic} {pt : P}
    (r : Executing c env last m n u st f fs (.atomicBegin obj h pt)) :
    Edit m st { running st with mode := .atomic obj h [] pt } := by
  have edit := Edit.atomic r.turn.ok (r.waits rfl) obj h [] pt (by simp)
  rw [r.pending] at edit
  exact edit

/-- A return to the reserved guard caller. The witness keeps the original
row and its effects, including the window boundary used for delivery. -/
def Decides (c : C) (env : Env) (last m n : Machine P) (st : Strand P) : Prop :=
  ∃ u f g gs results eff b w a,
    Executing c env last m n u st f (g :: gs) (.ret results) ∧
    GuardReturn env n u st f (g :: gs) results eff
      (windowStrand (running st) (g :: gs) (.ret results) b).windows w a ∧
    Quiet Any st.origin [] (popped u st.id f.act) w

/-- Keep the deciding step separate until the private counters have
either been published or returned to the saved caller. -/
def RowOutcome (c : C) (env : Env) (last m n : Machine P) (st : Strand P) : Prop :=
  Advance c env last m n st.id ∨ Decides c env last m n st

theorem RowOutcome.ordinary (h : RowOutcome c env last m n st)
    (plain : st.attempt = none ∨ st.member = true) : Advance c env last m n st.id := by
  rcases h with step | ⟨_, _, _, _, _, _, _, _, _, _, ret, _⟩
  · exact step
  rcases plain with no | mem
  · have bad := no.symm.trans ret.active
    cases bad
  · exact False.elim (Bool.false_ne_true (ret.context.symm.trans mem))

theorem controls (c : C) (env : Env) (openEnd : last.ended = none) :
    Controls c env last (RowOutcome c env last) := by
  intro m n u st f fs ctl accs eff b r run
  cases ctl with
  | goto pt =>
    left
    exact r.turn.quiet r.quiet (r.go pt) run
  | call =>
    left
    exact r.call run
  | tail =>
    left
    exact r.tail run
  | ret results =>
    rcases r.retCases b openEnd run with step | ⟨g, gs, w, a, eq, ret, quiet⟩
    · exact .inl step
    subst fs
    exact .inr ⟨u, f, g, gs, results, eff, b, w, a, r, ret, quiet⟩
  | start =>
    left
    exact r.start run
  | overlap =>
    left
    exact r.overlap run
  | join pt =>
    left
    exact r.turn.quiet r.quiet (r.joinMode pt f.children [] (fun _ h => h) (by simp)) run
  | joinOne dest pt =>
    left
    simp only [applyControl] at run
    split at run
    · rename_i x found
      have child := List.mem_of_find?_eq_some found
      exact r.turn.quiet r.quiet
        (r.joinMode pt [x] (f.children.filter (· != x)) (by simpa using child)
          (fun _ h => (List.mem_filter.mp h).1)) run
    · cases run
  | create kind walk value dest pt =>
    left
    simp only [applyControl] at run
    split at run
    · rename_i w create
      have q := Quiet.createObj (N := Any) (r.target dest List.mem_cons_self) create
      let k := u.counts f.origin
      exact r.counted q (r.go pt) { k with creations := k.creations + 1 } rfl rfl run
    · cases run
  | share obj dest pt =>
    left
    simp only [applyControl] at run
    split at run
    · rename_i w share
      have q := Quiet.shareObj (N := Any) (r.target dest List.mem_cons_self) share
      exact r.turn.quiet (r.quiet.trans q) (r.go pt) run
    · cases run
  | close handle dest pt =>
    left
    simp only [applyControl] at run
    split at run
    · rename_i w ps close
      obtain ⟨q, safe⟩ := Quiet.closeObj (N := Any) (stack := (f :: fs).map Frame.act) (r.target handle List.mem_cons_self)
        (r.target dest (List.mem_cons_of_mem _ List.mem_cons_self)) close
      rw [r.origin] at safe
      exact r.turn.quiet (r.quiet.trans q)
        (.go r.turn.ok r.frames pt (safe.append (qs := []) (by simp [Queue]))) run
    · cases run
  | scopeExit =>
    left
    exact r.exit b run
  | atomicBegin obj h pt =>
    left
    simp only [applyControl] at run
    split at run
    · cases run
    · split at run
      · rename_i w begin
        exact r.turn.quiet (r.quiet.trans (.beginAll begin)) r.beginAtomic run
      · cases run
  | atomicEnd pt =>
    left
    simp only [applyControl] at run
    split at run
    · rename_i w ps complete
      obtain ⟨q, safe⟩ := Quiet.complete (N := Any) (stack := (f :: fs).map Frame.act) (o := st.origin) complete
      rw [r.origin] at safe
      exact r.turn.quiet (r.quiet.trans q)
        (.hold r.turn.ok r.frames [] false pt st.attempt st.waitStates st.waitTurn (fun _ => rfl)
          (safe.append (qs := []) (by simp [Queue]))) run
    · cases run
  | host fn args waits dest writes pt =>
    left
    let k := (u.counts f.origin).hostCalls
    cases waits with
    | true =>
      simp only [applyControl, ↓reduceIte] at run
      split at run
      · cases run
      · simp only [Yields] at run
        subst run
        refine r.hostStep (eff := eff ++ [.host]) ?_ ?_ rfl
        · exact .emit _ _ _ (by simp [Kind])
        · exact r.waitHost k
    | false =>
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at run
      split at run
      · cases run
      · rename_i b hw
        split at run
        · rename_i w hd
          have values : env.inputs.hostValues f.origin k writes = true := by
            simpa [Control.receivesValue, k, r.quiet.count] using r.operands.value
          have out := Quiet.write (N := Any) (ids := []) (.inl (r.target dest List.mem_cons_self))
            (outcomeValue values) hd
          have argsWritten := Quiet.hostWrites (N := Any) (st := st)
            (fun p hp => r.target p (List.mem_cons_of_mem _ hp)) values hw
          simp only [Yields] at run
          subst run
          refine r.hostStep (eff := eff ++ [.host]) ?_ ?_ rfl
          · exact .trans (.emit _ _ _ (by simp [Kind])) (argsWritten.trans out)
          · exact r.go pt
        · cases run
  | input dest pt =>
    left
    simp only [applyControl] at run
    split at run
    · rename_i w write
      let k := u.counts f.origin
      have value : (env.inputs.inputValue f.origin k.inputs).targets = none := by
        simpa [Control.receivesValue, k, r.quiet.count] using r.operands.value
      have q := Quiet.write (N := Any) (ids := []) (.inl (r.target dest List.mem_cons_self)) value write
      exact r.counted q (r.go pt) { k with inputs := k.inputs + 1 } rfl rfl run
    · cases run
  | endExecution =>
    left
    simp only [applyControl] at run
    split at run
    · cases run
    · have live := r.turn.notEnded openEnd
      simp only [Yields] at run
      rw [run] at live
      unfold Machine.emit at live
      split at live <;> cases live

/-- The scheduler can reach a deciding return only on the row path.
All pending, join, host and atomic-mode steps retain ordinary progress. -/
theorem Turn.scheduledCases {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (d : Turn c env last m n st) (rows : RowsStayLocalIn c env last)
    (sites : SitesFaithfulIn c J V den env last) (choice : PermittedChoice J V env)
    (live : last.ended = none) (step : stepBy c env m st.id = some n) :
    Advance c env last m n st.id ∨
      (st.mode = .run ∧ st.pending = [] ∧ Decides c env last m n st) := by
  by_cases decision : st.mode = .run ∧ st.pending = [] ∧ Decides c env last m n st
  · exact .inr decision
  left
  refine d.dispatch rows ?_ (scheduled step)
  intro mode pending run
  rcases d.row rows sites choice (controls c env live) mode pending run with ordinary | ret
  · exact ordinary
  · exact False.elim (decision ⟨mode, pending, ret⟩)

/-- In particular, every scheduled step of a member preserves the full
lineage relation even while its caller is evaluating a guard. -/
theorem Turn.memberAdvance {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (d : Turn c env last m n st) (rows : RowsStayLocalIn c env last)
    (sites : SitesFaithfulIn c J V den env last) (choice : PermittedChoice J V env)
    (live : last.ended = none) (step : stepBy c env m st.id = some n)
    (plain : st.attempt = none ∨ st.member = true) : Advance c env last m n st.id := by
  rcases d.scheduledCases rows sites choice live step with ordinary | ⟨_, _, ret⟩
  · exact ordinary
  · exact RowOutcome.ordinary (.inr ret) plain

/-- Locate the obstruction to ordinary monotonicity on the given
prefix. The alternative identifies an executed deciding return, not
merely the presence of guard code in a body. -/
theorem prefixCases {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (rows : RowsStayLocalIn c env last) (sites : SitesFaithfulIn c J V den env last)
    (choice : PermittedChoice J V env) (live : last.ended = none) :
    Preserves c env last ∨
    ∃ m n st, Turn c env last m n st ∧ st.mode = .run ∧ st.pending = [] ∧
      Decides c env last m n st ∧ ¬ Advance c env last m n st.id := by
  by_cases exception : ∃ m n st, Turn c env last m n st ∧ st.mode = .run ∧ st.pending = [] ∧
      Decides c env last m n st ∧ ¬ Advance c env last m n st.id
  · exact .inr exception
  left
  apply preservesOfRows rows live
  intro m n t turn mode pending run
  rcases turn.row rows sites choice (controls c env live) mode pending run with ordinary | ret
  · exact ordinary
  · exact Classical.byContradiction fun bad => exception ⟨m, n, t, turn, mode, pending, ret, bad⟩

/-- The last test of a call guard inspects its delivered result.
This is a property of the test, independent of the earlier call rows. -/
def ReadsResult (a : GuardAttempt P) : Prop :=
  ∀ holding store b reads, evalTest holding (a.header.test []) store [] = .ok (b, reads) →
    ∀ acc ∈ reads, acc.place.root = a.result

private theorem resultTrace {a : GuardAttempt P} {reads : List Access} (w : Machine P)
    (s : StrandId) (onlyResult : ∀ acc ∈ reads, acc.place.root = a.result) :
    Trace Any a.receiver.1 [] w (guardCut w s a reads) := by
  let v := { w with store := w.store.setRoot a.result none }
  refine (Trace.same (m := w) (n := v) rfl).trans (Quiet.emit v s (a.resultEvents reads) ?_).trace
  have near : ∀ p : Place, p.root = a.result → Local a.receiver.1 p := by
    intro p eq act name bound
    have same : Root.binding a.receiver a.name = .binding act name := eq.symm.trans bound
    cases same
    exact self _
  intro k hk
  rcases List.mem_append.mp hk with listed | last
  · obtain ⟨acc, mem, rfl⟩ := List.mem_map.mp listed
    exact Or.inl (near _ (onlyResult acc mem))
  rcases List.mem_cons.mp last with rfl | last
  · exact Or.inl (near ⟨a.result, []⟩ rfl)
  obtain rfl := List.mem_singleton.mp last
  intro root mem
  exact ⟨a.receiver, a.name, List.mem_singleton.mp mem, .inl rfl⟩

/-- The return pops only its own frame. Both publication and retry
protect outside activations, including the final read and consumption
of the result in the caller. -/
theorem Decides.protect {y : StrandId} (decision : Decides c env last m n st)
    (tests : ∀ a, st.attempt = some a → ReadsResult a)
    (live : Active m y) (outside : ¬ y <+: st.origin) : Protected m n y := by
  obtain ⟨u, f, g, gs, results, eff, b, w, a, r, ret, q⟩ := decision
  have first : Quiet Any st.origin [] m (u.emit st.id (activationEnd u f.act)) :=
    r.quiet.trans (.emit _ _ _ (scopeKinds _ _ (.inl (r.stack.head.origin.trans r.origin.symm))))
  have trace : Trace Any st.origin [] m w :=
    first.trace.trans ((Trace.same (n := popped u st.id f.act) rfl).trans q.trace)
  have changed : Changes m w st.origin [] := by
    refine Changes.pop (r.stack.head.origin.trans r.origin.symm) ?_
    intro act ne
    rw [(q.store ((first.store r.turn.state.roots).1.drop f.act)).2]
    change _ ↔ act ∈ ((u.emit st.id (activationEnd u f.act)).store.dropActivation f.act).acts
    simp [Store.dropActivation, (first.store r.turn.state.roots).2, ne]
  have safe := protectOutside trace changed (r.turn.state.used live.present) outside (by simp)
  obtain ⟨p, hp, delivered⟩ := List.any_eq_true.mp ret.delivered
  have sub : a.receiver.1 <+: st.origin := by
    rw [r.origin]
    exact r.stack.head.dest p hp a.receiver a.name (beq_iff_eq.mp delivered)
  obtain ⟨answer, reads, eval, run⟩ := ret.decision
  have cut := resultTrace (a := a) w st.id (tests a ret.active _ _ _ _ eval)
  have tailTrace : Trace Any a.receiver.1 [] w n ∧ n.store.acts = w.store.acts := by
    have acts := (guardCut_roots st.id a reads
      (q.store ((first.store r.turn.state.roots).1.drop f.act)).1).2
    simp only [settleGuard] at run
    split at run
    · simp only [Yields] at run
      rw [run]
      have publish : Quiet Any a.receiver.1 [] (guardCut w st.id a reads)
          ((guardCut w st.id a reads).emit st.id (a.header.effects a.target)) := by
        refine .emit _ _ _ ?_
        intro k hk
        obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
        exact True.intro
      exact ⟨(cut.trans publish.trace).trans (.same rfl),
        (congrArg Store.acts (Machine.emit_store (guardCut w st.id a reads) st.id (a.header.effects a.target))).trans acts⟩
    · split at run
      · simp only [Yields] at run
        rw [run]
        exact ⟨cut.trans (.same rfl), acts⟩
      · cases run
  obtain ⟨later, acts⟩ := tailTrace
  obtain ⟨es, ext, _⟩ := id trace
  obtain ⟨more, after, _⟩ := id later
  have splitEvents := FrameStep.stepEvents_extend (a := m) (m := w) (n := n) ⟨es, ext.symm⟩ after
  have suffixEvents : stepEvents w n = more := by
    unfold stepEvents
    rw [after, ← Array.length_toList (xs := w.trace), List.drop_left]
  rw [← suffixEvents] at splitEvents
  intro act pre
  refine ⟨by rw [acts]; exact (safe act pre).1, ?_⟩
  intro e he acc access name
  rw [splitEvents] at he
  rcases List.mem_append.mp he with old | late
  · exact (safe act pre).2 e old acc access name
  have ok := later.kind late fun _ _ _ eq => by rw [access] at eq; cases eq
  rw [access] at ok
  change Allowed a.receiver.1 [] acc.place at ok
  rcases ok with here | ⟨_, impossible, _⟩
  · exact (here.extend sub).apart pre outside name
  · cases impossible

end Kernel.Lineage
