import Whitefoot.ConcurrencyProof.MemberOrdinaryStep

/-! # Releases, host outcomes, guards and completed joins

A successful join excludes every unfinished child before the machine
drops its initial activation. The result receiver is the starting
frame's selection. A reduction uses that frame's redirects.
-/

namespace Kernel.Ordinary

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
  {m u v t : Machine P} {a b : Strand P} {s : StrandId}
  {eff : List Effect} {ids : List StrandId} {next : P}

theorem notActive (ready : waitingAtJoin u ids = none) (child : s ∈ ids) : ¬ Active u s := by
  rintro ⟨d, found, active⟩
  have no := List.find?_eq_none.mp ready s child
  simp [found, active] at no

theorem currentOfStep (state : State m u) (counted : HandlesCountedIn u)
    (step : stepStrand c env u a.id = .next v eff) (found : u.strand? a.id = some a)
    (active : a.completed = false) : Current m u a := by
  obtain ⟨running, _, fuel⟩ := stepStrand_next_shape step
  refine ⟨state, counted, List.mem_of_find?_eq_some found, active, ?_⟩
  intro d hd unfinished par
  obtain ⟨ids, cs, k, mode, mem⟩ := par.waiting
  cases wait : waitingAtJoin u ids with
  | none => exact notActive wait mem ⟨d, state.index.lookup d hd, unfinished⟩
  | some i => simp [stepStrand, running, found, active, fuel, par.pending, mode, wait] at step

theorem Current.origin (cur : Current m u a) : u.originOf a.id = a.origin := by
  rw [Machine.originOf, cur.state.index.lookup a cur.mem]

theorem Current.top (cur : Current m u a) {f : Frame P} {fs : List (Frame P)}
    (frames : a.frames = f :: fs) : u.originOf a.id = f.origin := by
  simp only [cur.origin, Strand.origin, frames]

theorem Current.base (cur : Current m u a) : Built m u a u := .initial cur.state.refs

theorem Added.none (eq : v.strands = u.strands) : Added m u v b :=
  fun _ mem => .inl (eq ▸ mem)

theorem Current.known (cur : Current m u a) (stage : Stage m u a v) :
    ∀ f ∈ a.frames, Known v f.origin :=
  stage.index.frames a (stage.keep _ cur.mem)

theorem Current.reached (cur : Current m u a) {p : Place} (localRoot : Local m a.id p) :
    Local m a.id (a.reached p) := cur.ok.copies.redirect localRoot

theorem reachedCopies (a : Strand P) : a.reach.redirect = a.redirect := by
  unfold Strand.reach
  split <;> rfl

theorem copyTransfer (ok : Copies m a.id a.reach) (id : b.id = a.id)
    (redirect : b.redirect = a.redirect) : Copies m b.id b.reach := by
  intro e he
  rw [reachedCopies, redirect, ← reachedCopies a] at he
  rw [id]
  exact ok e he

theorem Current.noChange (cur : Current m u a) (stage : Stage m u a v)
    (frame : ∀ f ∈ b.frames, Known v f.origin) (ok : StrandOK m b)
    (owed : ∀ p ∈ b.pending, Owed m v b p)
    (id : b.id = a.id) (member : b.member = a.member) (within : b.within = a.within)
    (holding : b.holding = a.holding)
    (begun : ∀ o, b.mode.begun o = true → a.mode.begun o = true) :
    Resume m u a v b := by
  refine ⟨id, member, within, frame, ok, owed, ?_, ?_⟩
  · intro o held
    rw [holding] at held
    exact cur.holder stage cur.mem (held.imp_right (begun o))
  · intro d hd o own held
    rw [holding] at own
    rw [id]
    exact cur.state.exclusive _ cur.mem _ hd o own held

private theorem Current.pendingResult (cur : Current m u a) {p : Pending}
    {rest ps : List Pending} (pending : a.pending = p :: rest)
    (data : Built m u a v) (owed : ∀ x ∈ ps, Owed m v a x) :
    Move m u (v.setStrand { a with steps := a.steps + 1, pending := ps ++ rest }) a.id := by
  have stage := data.stage cur.state.index
  refine cur.finish stage (cur.noChange stage (cur.known stage) ?_ ?_ rfl rfl rfl rfl
    (fun _ h => h)) (.none data.strands)
  · exact ⟨cur.ok.frames, cur.ok.copies, cur.ok.host, cur.ok.joining, cur.ok.resultTo, cur.ok.result⟩
  · intro x hx
    rcases List.mem_append.mp hx with fresh | tail
    · exact (owed x fresh).move (fun _ z => z) rfl rfl
    · have old := cur.state.pending a cur.mem x (by rw [pending]; exact List.mem_cons_of_mem _ tail)
      exact old.move stage.zero rfl rfl

theorem Current.pendingStep (cur : Current m u a) {p : Pending} {rest : List Pending}
    (pending : a.pending = p :: rest)
    (step : Kernel.pendingStep u { a with steps := a.steps + 1, pending := rest } p = .next v eff) :
    Move m u v a.id := by
  have owed := cur.state.pending a cur.mem p (by rw [pending]; exact List.mem_cons_self)
  cases p with
  | release place w =>
    simp only [Kernel.pendingStep] at step
    split at step
    · rename_i t ps run
      cases step
      obtain ⟨data, fresh⟩ := cur.base.release (p := place) (w := w) owed run
      exact cur.pendingResult pending data fresh
    · cases step
  | endOfLife o r =>
    simp only [Kernel.pendingStep] at step
    split at step
    · rename_i t ps run
      cases step
      simp only [Owed] at owed
      obtain ⟨data, fresh⟩ := cur.base.endOfLife (r := r) owed.1 owed.2 run
      exact cur.pendingResult pending data fresh
    · cases step

/-- Advancing the instruction point leaves every saved selection alone. -/
theorem FrameOK.point {f : Frame P} (ok : FrameOK m s f) (next : P) :
    FrameOK m s { f with point := next } :=
  ⟨ok.act, ok.above, ok.same, ok.dest, ok.children⟩

def Stack (m v : Machine P) (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, Known v f.origin ∧ FrameOK m s f

theorem Current.stack (cur : Current m u a) (stage : Stage m u a v) :
    Stack m v a.id a.frames := fun f hf => ⟨cur.known stage f hf, cur.ok.frames f hf⟩

theorem Stack.tail {f : Frame P} {fs : List (Frame P)} (ok : Stack m v s (f :: fs)) :
    Stack m v s fs := fun g hg => ok g (List.mem_cons_of_mem _ hg)

theorem Stack.here {f : Frame P} {fs : List (Frame P)} (ok : Stack m v s (f :: fs)) (next : P) :
    Stack m v s ({ f with point := next } :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with eq | old
  · subst g
    obtain ⟨known, frame⟩ := ok f List.mem_cons_self
    exact ⟨known, frame.point next⟩
  · exact ok.tail g old

theorem Current.running (cur : Current m u a) (stage : Stage m u a v)
    (stack : Stack m v a.id b.frames) (mode : b.mode = .run)
    (id : b.id = a.id) (member : b.member = a.member) (within : b.within = a.within)
    (redirect : b.redirect = a.redirect) (resultTo : b.resultTo = a.resultTo)
    (result : ∀ val, b.result = some val → val.targets = none)
    (owed : ∀ p ∈ b.pending, Owed m v b p)
    (live : ∀ o ∈ b.holding, Live v o)
    (exclusive : ∀ d ∈ u.strands, ∀ o, o ∈ b.holding → o ∈ d.holding → b.id = d.id) :
    Resume m u a v b := by
  refine ⟨id, member, within, fun f hf => (stack f hf).1, ?_, owed, ?_, exclusive⟩
  · refine ⟨?_, copyTransfer cur.ok.copies id redirect, ?_, ?_, ?_, result⟩
    · rw [id]
      exact fun f hf => (stack f hf).2
    · simp [mode]
    · simp [mode]
    · rw [id, resultTo]
      exact cur.ok.resultTo
  · intro o held
    exact live o (by simpa [mode, Mode.begun] using held)

theorem Current.resumeRun (cur : Current m u a) (stage : Stage m u a v)
    {fs : List (Frame P)} {ps : List Pending} (stack : Stack m v a.id fs)
    (owed : ∀ p ∈ ps, Owed m v a p) :
    Resume m u a v { a with frames := fs, mode := .run, pending := ps, steps := a.steps + 1 } :=
  cur.running stage stack rfl rfl rfl rfl rfl rfl cur.ok.result
    (fun p hp => (owed p hp).move (fun _ z => z) rfl rfl)
    (fun _ ho => cur.holder stage cur.mem (.inl ho))
    (fun d hd o ha hb => cur.state.exclusive _ cur.mem d hd o ha hb)

theorem Current.goto (cur : Current m u a) (stage : Stage m u a v)
    (pending : a.pending = []) (next : P) :
    Resume m u a v (Strand.goto { a with mode := .run, steps := a.steps + 1 } next) := by
  have stack := cur.stack stage
  have empty : ∀ p ∈ a.pending, Owed m v a p := by simp [pending]
  cases frames : a.frames with
  | nil =>
    simp only [Strand.goto, frames]
    rw [frames] at stack
    exact cur.resumeRun stage stack empty
  | cons f fs =>
    rw [frames] at stack
    simp only [Strand.goto, frames]
    exact cur.resumeRun stage (stack.here next) empty

theorem Current.host (cur : Current m u a) {dest : Place} {val : Held}
    (mode : a.mode = .host dest next) (pending : a.pending = [])
    (value : val.targets = none)
    (run : lifecycleWrite (u.emit a.id [.hostOutcome]) a.id a.writes (a.reached dest) val = .ok v) :
    Move m u (v.setStrand (Strand.goto { a with mode := .run, steps := a.steps + 1 } next)) a.id := by
  have data := (cur.base.emit [.hostOutcome] (by simp [Checks])).write
    (cur.reached (cur.ok.host _ _ mode)) value run
  have stage := data.stage cur.state.index
  exact cur.finish stage (cur.goto stage pending next) (.none data.strands)

private theorem scopeNoWrite (W : Place → Prop) (s : Store) (act : ActId) :
    ∀ k ∈ activationEnd s act, Checks W k := by
  unfold activationEnd
  split <;> simp [Checks]

theorem Stage.drop (stage : Stage m u a v) {acts : List ActId}
    (children : ∀ act ∈ acts, Changes u (u.originOf a.id) act) :
    Stage m u a { v with store := acts.foldl Store.dropActivation v.store } := by
  suffices ∀ s : Store, Refs m s →
      Refs m (acts.foldl Store.dropActivation s) ∧
      ∀ act, ¬ (act ∈ s.acts ↔ act ∈ (acts.foldl Store.dropActivation s).acts) →
        Changes u (u.originOf a.id) act by
    obtain ⟨refs, changed⟩ := this _ stage.refs
    exact stage.store refs changed
  induction acts with
  | nil => exact fun _ h => ⟨h, fun _ ne => (ne Iff.rfl).elim⟩
  | cons x xs ih =>
    intro s refs
    obtain ⟨kept, changed⟩ := ih (fun _ mem => children _ (List.mem_cons_of_mem _ mem))
      _ (refs.drop x)
    refine ⟨kept, ?_⟩
    intro act ne
    by_cases eq : act = x
    · subst act
      exact children _ List.mem_cons_self
    · apply changed
      intro rest
      have here : act ∈ s.acts ↔ act ∈ (s.dropActivation x).acts :=
        by simp [Store.dropActivation, eq]
      exact ne (here.trans rest)

theorem Current.join (cur : Current m u a) {cells : List Cell}
    (mode : a.mode = .joining ids cells next) (pending : a.pending = [])
    (ready : waitingAtJoin u ids = none)
    (reduced : reduceCells (u.emit a.id (ids.map EvKind.join)) a.id a.reach
      (ids.map (fun i => (i, 0))) 0 cells = .ok v)
    (joined : joinResults v a.id a.reach ids = .ok t) :
    let acts : List ActId := ids.map (fun i => (i, 0))
    let logged := t.emit a.id (acts.flatMap (activationEnd t.store))
    let final := { logged with store := acts.foldl Store.dropActivation logged.store }
    Move m u (final.setStrand (Strand.goto { a with mode := .run, steps := a.steps + 1 } next)) a.id := by
  obtain ⟨children, targets⟩ := cur.ok.joining _ _ _ mode
  have first := cur.base.emit (ids.map EvKind.join) (by simp [Checks])
  have second := first.reductions (fun cl hc => cur.reached (targets cl hc)) reduced
  have third : Built m u a t := by
    refine second.results ?_ joined
    intro i hi x lookup p val dest result
    obtain ⟨j, eq⟩ := children i hi
    have ok := cur.state.strands _ (List.mem_of_find?_eq_some lookup)
    have loc := ok.resultTo a.origin j ((idOf lookup).trans eq) p dest
    exact ⟨cur.reached (loc.change cur.ok.sameOrigin), ok.result val result⟩
  let acts : List ActId := ids.map (fun i => (i, 0))
  have endLog := third.emit (acts.flatMap (activationEnd t.store)) (by
    intro k hk
    obtain ⟨act, _, key⟩ := List.mem_flatMap.mp hk
    exact scopeNoWrite _ _ act k key)
  have stage := (endLog.stage cur.state.index).drop (acts := acts) (by
    intro act hact
    obtain ⟨id, mem, rfl⟩ := List.mem_map.mp hact
    rw [cur.origin]
    exact .inr ⟨children _ mem, notActive ready mem⟩)
  exact cur.finish stage (cur.goto stage pending next) (.none endLog.strands)

private theorem Current.atomicWait (cur : Current m u a) {o : ObjId} {header : Atomic}
    {seen prior : List (Held × Nat)} (mode : a.mode = .atomic o header prior next)
    (pending : a.pending = []) (data : Built m u a v) :
    Move m u (v.setStrand { a with steps := a.steps + 1, mode := .atomic o header seen next }) a.id := by
  have stage := data.stage cur.state.index
  refine cur.finish stage (cur.noChange stage (cur.known stage) ?_ ?_ rfl rfl rfl rfl ?_)
    (.none data.strands)
  · exact ⟨cur.ok.frames, cur.ok.copies, by simp, by simp, cur.ok.resultTo, cur.ok.result⟩
  · simp [pending]
  · intro q begun
    rw [mode]
    exact begun

private theorem Current.atomicEffect (cur : Current m u a) {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} (mode : a.mode = .atomic o header seen next)
    (pending : a.pending = []) (data : Built m u a v)
    (free : u.strands.any (fun x => x.id != a.id && x.holding.contains o) = false) :
    Move m u (v.setStrand (Strand.goto { a with
      steps := a.steps + 1
      mode := .run
      holding := [o]
      readOnly := header.readOnly } next)) a.id := by
  have stage := data.stage cur.state.index
  have live : Live v o := cur.holder stage cur.mem (.inr (by simp [mode, Mode.begun]))
  have exclusive : ∀ d ∈ u.strands, ∀ q ∈ [o], q ∈ d.holding → a.id = d.id := by
    intro d hd q hq held
    cases List.mem_singleton.mp hq
    by_cases eq : d.id = a.id
    · exact eq.symm
    have conflict : u.strands.any (fun x => x.id != a.id && x.holding.contains o) = true :=
      List.any_eq_true.mpr ⟨d, hd, by simp [eq, held]⟩
    simp [free] at conflict
  have resume (fs : List (Frame P)) (stack : Stack m v a.id fs) :
      Resume m u a v { a with
        frames := fs
        steps := a.steps + 1
        mode := .run
        holding := [o]
        readOnly := header.readOnly } := by
    refine cur.running stage stack rfl rfl rfl rfl rfl rfl cur.ok.result ?_ ?_ exclusive
    · simp [pending]
    · simpa using live
  have stack := cur.stack stage
  refine cur.finish stage ?_ (.none data.strands)
  cases frames : a.frames with
  | nil =>
    simp only [Strand.goto, frames]
    rw [frames] at stack
    exact resume _ stack
  | cons f fs =>
    simp only [Strand.goto, frames]
    rw [frames] at stack
    exact resume _ (stack.here next)

theorem Current.atomicStep (cur : Current m u a) {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} (mode : a.mode = .atomic o header seen next)
    (pending : a.pending = [])
    (step : Kernel.atomicStep u { a with steps := a.steps + 1 } o header seen next = .next v eff) :
    Move m u v a.id := by
  simp only [Kernel.atomicStep] at step
  split at step
  · rename_i p hp
    split at step
    · cases step
      exact cur.atomicWait mode pending (cur.base.emit
        [.access { kind := .read, place := p }] (by simp [Checks, Access.writes]))
    · cases step
  · split at step
    · cases step
    rename_i free
    have alone : u.strands.any (fun x => x.id != a.id && x.holding.contains o) = false :=
      by simpa using free
    split at step
    · cases step
    · rename_i reads run
      cases step
      apply cur.atomicEffect mode pending _ alone
      apply cur.base.emit
      intro k hk
      rcases List.mem_cons.mp hk with rfl | read
      · trivial
      · exact testReads run _ _ read
    · split at step
      · cases step
        exact cur.atomicWait mode pending cur.base
      · cases step

end Kernel.Ordinary
