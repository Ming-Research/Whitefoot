module

public import Whitefoot.ConcurrencyProof.MemberOrdinaryStep

/-! # Releases, host outcomes, guards and completed joins

A successful join excludes every unfinished child before the machine
drops its initial activation. The result receiver is the starting
frame's selection. A reduction uses that frame's redirects.
-/

@[expose] public section


namespace Kernel.Ordinary

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {T : CellDomain}
  {m u v t : Machine P} {a b : Strand P} {s : StrandId}
  {eff : List Effect} {ids : List StrandId} {next : P}

theorem notActive (ready : waitingAtJoin u ids = none) (child : s ∈ ids) : ¬ Active u s := by
  rintro ⟨d, found, active⟩
  have no := List.find?_eq_none.mp ready s child
  simp [found, active] at no

theorem currentOfStep (state : State m u)
    (step : stepStrand c env u a.id = .next v eff) (found : u.strand? a.id = some a)
    (active : a.completed = false) : Current m u a := by
  obtain ⟨running, _, fuel⟩ := stepStrand_next_shape step
  refine ⟨state, List.mem_of_find?_eq_some found, active, ?_⟩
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

theorem Current.noChange (cur : Current m u a)
    (frame : ∀ f ∈ b.frames, Known v f.origin) (ok : StrandOK m b)
    (owed : ∀ p ∈ b.pending, Owed m v b p)
    (id : b.id = a.id) (member : b.member = a.member) (within : b.within = a.within)
    (holding : b.holding = a.holding) :
    Resume m u a v b := by
  refine ⟨id, member, within, frame, ok, owed, ?_⟩
  intro d hd o own held
  rw [holding] at own
  rw [id]
  exact cur.state.exclusive _ cur.mem _ hd o own held

theorem scopeNoWrite (W : Access → Prop) (m : Machine P) (act : ActId) :
    ∀ k ∈ activationEnd m act, Checks W k := by
  intro k hk
  obtain ⟨roots, rfl⟩ := activationEnd_scope hk
  trivial

/-- The stage reads neither binding lifetimes nor the end, so it holds of
any machine with the same strands, records, counts, objects, trace and
store. -/
theorem Stage.same (stage : Stage m u a v) (w : Machine P) (strands : w.strands = v.strands)
    (members : w.members = v.members) (origins : w.origins = v.origins)
    (objects : w.objects = v.objects) (trace : w.trace = v.trace) (store : w.store = v.store) :
    Stage m u a w := by
  have counts : ∀ x, w.counts x = v.counts x := fun x => by simp only [Machine.counts, origins]
  have obj : ∀ o, w.obj? o = v.obj? o := fun o => by simp only [Machine.obj?, objects]
  refine ⟨stage.index.data strands members (fun y => Nat.le_of_eq (by rw [counts])) ?_,
    by rw [store]; exact stage.refs, fun d hd => by rw [strands]; exact stage.keep d hd,
    fun p hp => by rw [members]; exact stage.members p hp, by rw [trace]; exact stage.log,
    ?_, ?_⟩
  · intro o present
    rw [counts]
    exact stage.index.objects o (by rw [← obj]; exact present)
  · intro o z
    obtain ⟨ob, look, empty⟩ := stage.zero o z
    exact ⟨ob, by rw [obj]; exact look, empty⟩
  · intro act ne
    rw [store] at ne
    exact stage.acts act ne

theorem Stage.drop (stage : Stage m u a v) {acts : List ActId}
    (children : ∀ act ∈ acts, Changes u (u.originOf a.id) act) :
    Stage m u a (v.dropActivations acts) := by
  suffices ∀ s : Store, Refs m s →
      Refs m (acts.foldl Store.dropActivation s) ∧
      ∀ act, ¬ (act ∈ s.acts ↔ act ∈ (acts.foldl Store.dropActivation s).acts) →
        Changes u (u.originOf a.id) act by
    obtain ⟨refs, changed⟩ := this _ stage.refs
    exact (stage.store refs changed).same _ rfl rfl rfl rfl rfl rfl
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

/-- A write of a value at a selected place keeps the stage and the
strands. -/
theorem Stage.write (stage : Stage m u a v) (cur : Current m u a) {p : Place} {val : Held}
    (loc : Local m a.id p) (owned : val.targets = none)
    (run : lifecycleWrite v a.id a.writes p val = .ok t) : Stage m u a t ∧ t.strands = v.strands := by
  simp only [lifecycleWrite] at run
  split at run
  · rename_i s defined put
    cases run
    obtain ⟨refs, acts⟩ := stage.refs.put put (by
      intro _ w eq
      cases eq
      exact .value owned)
    have same := stage.store refs (by rw [acts]; exact fun _ ne => (ne Iff.rfl).elim)
    have granted : Granted m u a p :=
      Granted.admitted (a := { kind := .write, place := p }) loc rfl (Bool.and_eq_true_iff.mp defined).2
    refine ⟨same.emit cur _ ?_, Machine.emit_strands _ _ _⟩
    intro k mem
    have keys : ∀ x, EvKind.ofWrite x p val = [.access x] := by
      intro x
      cases hp : p.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, owned, hp, RowEvent.toEvKind]
    rw [keys, List.mem_singleton] at mem
    subst k
    exact ⟨loc, fun _ => .inl ⟨granted.1, .inl granted.2⟩⟩
  · cases run

/-- Ordered writes of values at selected places, as a return delivers
its results and the host writes through a call's arguments. -/
theorem Stage.pairs (stage : Stage m u a v) (cur : Current m u a) {ws : List (Place × Held)}
    (ok : ∀ x ∈ ws, Local m a.id x.1 ∧ x.2.targets = none)
    (run : Kernel.writePairs v a.id a.writes ws = .ok t) : Stage m u a t ∧ t.strands = v.strands := by
  induction ws generalizing v with
  | nil =>
    change (Except.ok v : Except String (Machine P)) = .ok t at run
    cases run
    exact ⟨stage, rfl⟩
  | cons x rest ih =>
    obtain ⟨p, val⟩ := x
    rw [Kernel.writePairs] at run
    split at run
    · rename_i mid write
      have here := ok (p, val) List.mem_cons_self
      obtain ⟨next, same⟩ := stage.write cur here.1 here.2 write
      obtain ⟨final, last⟩ := ih next (fun x hx => ok x (List.mem_cons_of_mem _ hx)) run
      exact ⟨final, last.trans same⟩
    · cases run

theorem ownedPairs (ps : List Place) (vs : List Owned) :
    ∀ x ∈ ps.zip (vs.map Held.owned), x.2.targets = none := by
  induction ps generalizing vs with
  | nil => simp
  | cons p ps ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      intro x mem
      change x ∈ (p, Held.owned v) :: ps.zip (vs.map Held.owned) at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · rfl
      · exact ih vs _ rest

/-- The pairs a strand writes are at places it reaches from places its
row selected. -/
theorem pairsLocal {st : Strand P} {ds : List Place} {vals : List Held}
    (places : ∀ p ∈ ds, Local m st.id p) (copies : Copies m st.id st.reach)
    (values : ∀ x ∈ ds.zip vals, x.2.targets = none) :
    ∀ x ∈ (ds.map st.reached).zip vals, Local m st.id x.1 ∧ x.2.targets = none := by
  induction ds generalizing vals with
  | nil => simp
  | cons p ps ih =>
    cases vals with
    | nil => simp
    | cons y ys =>
      intro x mem
      change x ∈ (st.reached p, y) :: (ps.map st.reached).zip ys at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨copies.redirect (places p List.mem_cons_self), values (p, y) List.mem_cons_self⟩
      · exact ih (fun q hq => places q (List.mem_cons_of_mem _ hq))
          (fun z hz => values z (List.mem_cons_of_mem _ hz)) x rest

/-- The host supplies values, as its outcome and through the arguments
[HOST-3]. -/
theorem hostValue {inputs : Kernel.Inputs} {key : StrandId} {k : Nat} {places : List Place}
    (values : inputs.hostValues key k places = true) :
    (inputs.hostOutcome key k).targets = none ∧
      ∀ x ∈ places.zip (inputs.hostWrites key k), x.2.targets = none := by
  simp only [Kernel.Inputs.hostValues, Bool.and_eq_true, List.all_eq_true] at values
  exact ⟨by simpa using values.1, fun x hx => by simpa using values.2 x hx⟩

/-- A tail transfer's replaced activation, or a returning context's last
one, leaves the store once the strand's earlier releases are done. Its
origin is the strand's running one. -/
theorem Current.drop (cur : Current m u a) {act : ActId} {rest : List Pending}
    (pending : a.pending = .drop act :: rest) (origin : act.1 = a.origin) (done : Bool) :
    Move m u (((u.emit a.id (activationEnd u act)).dropActivation act).setStrand
      { a with steps := a.steps + 1, pending := rest, completed := done }) a.id := by
  have first := cur.base.emit (activationEnd u act) (scopeNoWrite _ _ _)
  have stage : Stage m u a ((u.emit a.id (activationEnd u act)).dropActivations [act]) :=
    (first.stage cur.state.index).drop (by
      intro x hx
      cases List.mem_singleton.mp hx
      exact .inl (by rw [cur.origin]; exact origin))
  refine cur.finish stage (cur.noChange (cur.known stage) ?_ ?_ rfl rfl rfl rfl) (.none first.strands)
  · exact ⟨cur.ok.frames, cur.ok.copies, cur.ok.host, cur.ok.joining, cur.ok.resultTo,
      cur.ok.result, cur.ok.atomic⟩
  · intro x hx
    have old := cur.state.pending a cur.mem x (by rw [pending]; exact List.mem_cons_of_mem _ hx)
    exact old.move stage.zero rfl rfl rfl

theorem Current.pendingResult (cur : Current m u a) {p : Pending}
    {rest ps : List Pending} (pending : a.pending = p :: rest)
    (data : Built m u a v) (owed : ∀ x ∈ ps, Owed m v a x) :
    Move m u (v.setStrand { a with steps := a.steps + 1, pending := ps ++ rest }) a.id := by
  have stage := data.stage cur.state.index
  refine cur.finish stage (cur.noChange (cur.known stage) ?_ ?_ rfl rfl rfl rfl) (.none data.strands)
  · exact ⟨cur.ok.frames, cur.ok.copies, cur.ok.host, cur.ok.joining, cur.ok.resultTo,
      cur.ok.result, cur.ok.atomic⟩
  · intro x hx
    rcases List.mem_append.mp hx with fresh | tail
    · exact (owed x fresh).move (fun _ z => z) rfl rfl rfl
    · have old := cur.state.pending a cur.mem x (by rw [pending]; exact List.mem_cons_of_mem _ tail)
      exact old.move stage.zero rfl rfl rfl

theorem Current.pendingStep (cur : Current m u a) {p : Pending} {rest : List Pending}
    (pending : a.pending = p :: rest)
    (step : Kernel.pendingStep u { a with steps := a.steps + 1, pending := rest } p = .next v eff) :
    Move m u v a.id := by
  have owed := cur.state.pending a cur.mem p (by rw [pending]; exact List.mem_cons_self)
  have look := cur.state.index.lookup a cur.mem
  cases p with
  | release place w =>
    simp only [Kernel.pendingStep] at step
    split at step
    · rename_i t ps run
      cases step
      obtain ⟨data, fresh⟩ := cur.base.release (p := place) (w := w)
        ⟨a, _, rest, look, pending, .inl ⟨w, rfl⟩⟩ owed run
      exact cur.pendingResult pending data fresh
    · cases step
  | endOfLife o r =>
    simp only [Kernel.pendingStep] at step
    split at step
    · rename_i t ps run
      cases step
      simp only [Owed] at owed
      obtain ⟨data, fresh⟩ := cur.base.endOfLife (r := r)
        (fun ob found => ⟨a, _, rest, look, pending, .inr ⟨ob, o, r, found, rfl, rfl⟩⟩) owed.1 owed.2 run
      exact cur.pendingResult pending data fresh
    · cases step
  | drop act =>
    simp only [Kernel.pendingStep] at step
    split at step
    · cases step
    · cases step
      change act.1 = a.origin at owed
      exact cur.drop pending owed _

/-- Advancing the instruction point leaves every saved selection alone. -/
theorem FrameOK.point {f : Frame P} (ok : FrameOK m s f) (next : P) :
    FrameOK m s { f with point := next } :=
  ⟨ok.act, ok.above, ok.same, ok.dests, ok.children⟩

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

theorem Current.running (cur : Current m u a)
    (stack : Stack m v a.id b.frames) (mode : b.mode = .run)
    (id : b.id = a.id) (member : b.member = a.member) (within : b.within = a.within)
    (redirect : b.redirect = a.redirect) (resultTo : b.resultTo = a.resultTo)
    (result : ∀ val, b.result = some val → val.targets = none)
    (owed : ∀ p ∈ b.pending, Owed m v b p)
    (exclusive : ∀ d ∈ u.strands, ∀ o, o ∈ b.holding → o ∈ d.holding → b.id = d.id) :
    Resume m u a v b := by
  refine ⟨id, member, within, fun f hf => (stack f hf).1, ?_, owed, exclusive⟩
  · refine ⟨?_, copyTransfer cur.ok.copies id redirect, ?_, ?_, ?_, result, by simp [mode]⟩
    · rw [id]
      exact fun f hf => (stack f hf).2
    · simp [mode]
    · simp [mode]
    · rw [id, resultTo]
      exact cur.ok.resultTo

theorem Current.resumeRun (cur : Current m u a)
    {fs : List (Frame P)} {ps : List Pending} {wins : List (ActId × List WindowExtent)}
    (stack : Stack m v a.id fs)
    (owed : ∀ p ∈ ps,
      Owed m v { a with
        frames := fs, mode := .run, pending := ps, steps := a.steps + 1, windows := wins } p) :
    Resume m u a v { a with
      frames := fs, mode := .run, pending := ps, steps := a.steps + 1, windows := wins } :=
  cur.running stack rfl rfl rfl rfl rfl rfl cur.ok.result owed
    (fun d hd o ha hb => cur.state.exclusive _ cur.mem d hd o ha hb)

theorem Current.goto (cur : Current m u a) (stage : Stage m u a v)
    (pending : a.pending = []) (next : P) :
    Resume m u a v (Strand.goto { a with mode := .run, steps := a.steps + 1 } next) := by
  have stack := cur.stack stage
  cases frames : a.frames with
  | nil =>
    simp only [Strand.goto]
    rw [frames] at stack
    exact cur.resumeRun stack (by simp [pending])
  | cons f fs =>
    rw [frames] at stack
    simp only [Strand.goto]
    exact cur.resumeRun (stack.here next) (by simp [pending])

/-- The host resumes the strand with the value it produced, at the
destination the row selected. -/
theorem Current.host (cur : Current m u a) {k : Nat} {dest : Place} {ws : List Place}
    {val : Held} (mode : a.mode = .host k dest ws next (some val)) (pending : a.pending = [])
    (run : lifecycleWrite (u.emit a.id [.hostResume k]) a.id a.writes (a.reached dest) val = .ok v) :
    Move m u (v.setStrand (Strand.goto { a with mode := .run, steps := a.steps + 1 } next)) a.id := by
  obtain ⟨target, _, value⟩ := cur.ok.host _ _ _ _ _ mode
  have data := (cur.base.emit [.hostResume k] (by simp [Checks])).write
    (cur.reached target) (value val rfl) run
  have stage := data.stage cur.state.index
  exact cur.finish stage (cur.goto stage pending next) (.none data.strands)

theorem Current.join (cur : Current m u a) {cells : List Cell}
    (mode : a.mode = .joining ids cells next) (pending : a.pending = [])
    (ready : waitingAtJoin u ids = none)
    (reduced : reduceCells (u.emit a.id (ids.map EvKind.join)) a.id a.reach
      (ids.map (fun i => (i, 0))) 0 cells = .ok v)
    (joined : joinResults v a.id a.reach ids = .ok t) :
    let acts : List ActId := ids.map (fun i => (i, 0))
    let logged := t.emit a.id (acts.flatMap (activationEnd t))
    let final := logged.dropActivations acts
    Move m u (final.setStrand (Strand.goto { a with mode := .run, steps := a.steps + 1 } next)) a.id := by
  obtain ⟨children, targets, family⟩ := cur.ok.joining _ _ _ mode
  have first := cur.base.emit (ids.map EvKind.join) (by simp [Checks])
  have second := first.reductions
    (fun cl hc _ _ of_ => cur.reached (Local.part (c := cl.places) (targets cl hc) of_.2.2)) (by
    intro reduces act hact
    obtain ⟨id, mem, rfl⟩ := List.mem_map.mp hact
    exact family reduces id mem) reduced
  have third : Built m u a t := by
    refine second.results ?_ joined
    intro i hi x lookup p val dest result
    obtain ⟨j, eq⟩ := children i hi
    have ok := cur.state.strands _ (List.mem_of_find?_eq_some lookup)
    have loc := ok.resultTo a.origin j ((idOf lookup).trans eq) p dest
    exact ⟨cur.reached (loc.change cur.ok.sameOrigin), ok.result val result⟩
  let acts : List ActId := ids.map (fun i => (i, 0))
  have endLog := third.emit (acts.flatMap (activationEnd t)) (by
    intro k hk
    obtain ⟨act, _, key⟩ := List.mem_flatMap.mp hk
    exact scopeNoWrite _ _ act k key)
  have stage := (endLog.stage cur.state.index).drop (acts := acts) (by
    intro act hact
    obtain ⟨id, mem, rfl⟩ := List.mem_map.mp hact
    rw [cur.origin]
    exact .inr ⟨children _ mem, notActive ready mem⟩)
  exact cur.finish stage (cur.goto stage pending next) (.none endLog.strands)

theorem Current.atomicWait (cur : Current m u a) {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)}
    (pending : a.pending = []) (framed : a.frames ≠ []) (bound : seen.length ≤ header.words.length)
    (data : Built m u a v) :
    Move m u (v.setStrand { a with steps := a.steps + 1, mode := .atomic o header seen next }) a.id := by
  have stage := data.stage cur.state.index
  refine cur.finish stage (cur.noChange (cur.known stage) ?_ ?_ rfl rfl rfl rfl)
    (.none data.strands)
  · exact ⟨cur.ok.frames, cur.ok.copies, by simp, by simp, cur.ok.resultTo, cur.ok.result,
      fun _ _ _ _ eq => by cases eq; exact ⟨framed, bound⟩⟩
  · simp [pending]

theorem Current.atomicEffect (cur : Current m u a) {o : ObjId} {header : Atomic}
    (ro : Bool) (attempt : Option (GuardAttempt P)) (states : Option (List (Option Held))) (turn : Option Nat)
    (pending : a.pending = []) (data : Built m u a v)
    (free : (header.held o).any (fun i => u.strands.any fun x => x.id != a.id && x.holding.contains i) = false) :
    Move m u (v.setStrand (Strand.goto { a with
      steps := a.steps + 1
      mode := .run
      holding := header.held o
      readOnly := ro, attempt, waitStates := states, waitTurn := turn } next)) a.id := by
  have stage := data.stage cur.state.index
  have exclusive : ∀ d ∈ u.strands, ∀ q ∈ header.held o, q ∈ d.holding → a.id = d.id := by
    intro d hd q hq held
    by_cases eq : d.id = a.id
    · exact eq.symm
    have conflict : (header.held o).any (fun i => u.strands.any fun x => x.id != a.id && x.holding.contains i) =
        true :=
      List.any_eq_true.mpr ⟨q, hq, List.any_eq_true.mpr ⟨d, hd, by simp [eq, held]⟩⟩
    rw [free] at conflict
    cases conflict
  have resume (fs : List (Frame P)) (stack : Stack m v a.id fs) :
      Resume m u a v { a with
        frames := fs
        steps := a.steps + 1
        mode := .run
        holding := header.held o
        readOnly := ro, attempt, waitStates := states, waitTurn := turn } := by
    refine cur.running stack rfl rfl rfl rfl rfl rfl cur.ok.result ?_ exclusive
    simp [pending]
  have stack := cur.stack stage
  refine cur.finish stage ?_ (.none data.strands)
  cases frames : a.frames with
  | nil =>
    simp only [Strand.goto]
    rw [frames] at stack
    exact resume _ stack
  | cons f fs =>
    simp only [Strand.goto]
    rw [frames] at stack
    exact resume _ (stack.here next)

/-- A strand at an atomic statement reads the words of its guard, then the
places its test names. -/
theorem Current.atomicStep (cur : Current m u a) {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} (pending : a.pending = []) (mode : a.mode = .atomic o header seen next)
    (word : ∀ p, header.words[seen.length]? = some p → Local m a.id p)
    (test : ∀ b reads, header.words[seen.length]? = none →
      evalTest (header.held o) (header.test (seen.map (·.1))) u.store [] = .ok (b, reads) →
      ∀ r ∈ reads, Local m a.id r.place)
    (step : Kernel.atomicStep u { a with steps := a.steps + 1 } o header seen next = .next v eff) :
    Move m u v a.id := by
  obtain ⟨framed, _⟩ := cur.ok.atomic _ _ _ _ mode
  simp only [Kernel.atomicStep] at step
  split at step
  · rename_i p hp
    split at step
    · cases step
      refine cur.atomicWait pending framed ?_ (cur.base.emit
        [.access { kind := .read, place := p }] ?_)
      · have := (List.getElem?_eq_some_iff.mp hp).1
        simp
        omega
      · intro k hk
        cases List.mem_singleton.mp hk
        exact ⟨word p hp, by simp [Access.writes]⟩
    · cases step
  · rename_i full
    split at step
    · cases step
    rename_i free
    have alone := Bool.eq_false_iff.mpr free
    split at step
    · split at step
      · cases step
      · split at step
        · cases step
        · cases step
          exact cur.atomicEffect true _ none none pending cur.base alone
    · split at step
      · cases step
      · rename_i reads run
        cases step
        apply cur.atomicEffect header.readOnly a.attempt a.waitStates a.waitTurn pending _ alone
        apply cur.base.emit
        intro k hk
        rcases List.mem_append.mp hk with effect | read
        · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of effect
          trivial
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp read
          exact ⟨test _ _ full run r hr, by simp [testReads run r hr]⟩
      · split at step
        · cases step
          exact cur.atomicWait pending framed (Nat.zero_le _) cur.base
        · cases step

end Kernel.Ordinary
