module

public import Whitefoot.ConcurrencyProof.MemberOrdinaryLaunch
public import Whitefoot.ConcurrencyProof.MemberOrdinaryModes

/-! # Control after a successful row

Keep the pre-row strand for all selections, including the saved result
destinations. A call or a tail transfer creates a binding in the running
origin. A start creates a distinct context and can send only values. At a
taken site the starter waits for all the strands that inherited its reach.
A waiting host call keeps the places its row selected, through which the
host later writes values.
-/

@[expose] public section


namespace Kernel.Ordinary

variable {P : Type} {m u v w t : Machine P} {a : Strand P} {f : Frame P}
  {fs : List (Frame P)} {es : List RowEvent} {env : Env} {next : P}
  {eff : List Effect} {wins : List (ActId × List WindowExtent)}

structure RowStart (m u : Machine P) (a : Strand P) (f : Frame P) (fs : List (Frame P)) : Prop where
  cur : Current m u a
  frames : a.frames = f :: fs
  mode : a.mode = .run
  pending : a.pending = []

namespace RowStart

theorem origin (r : RowStart m u a f fs) : u.originOf a.id = f.origin :=
  r.cur.top r.frames

theorem frame (r : RowStart m u a f fs) : FrameOK m a.id f :=
  r.cur.ok.frames f (by rw [r.frames]; exact List.mem_cons_self)

theorem stack (r : RowStart m u a f fs) (stage : Stage m u a v) : Stack m v a.id (f :: fs) := by
  rw [← r.frames]
  exact r.cur.stack stage

theorem resume (r : RowStart m u a f fs) {gs : List (Frame P)}
    (stack : Stack m v a.id gs) :
    Resume m u a v { a with steps := a.steps + 1, windows := wins, frames := gs } := by
  simp only [r.mode, r.pending]
  exact r.cur.resumeRun stack (by simp)

theorem go (r : RowStart m u a f fs) (stage : Stage m u a v)
    (same : v.strands = u.strands) (k : P) :
    Move m u (v.setStrand { a with steps := a.steps + 1, windows := wins, frames := { f with point := k } :: fs }) a.id :=
  r.cur.finish stage (r.resume ((r.stack stage).here k)) (.none same)

theorem owed (r : RowStart m u a f fs) (stage : Stage m u a v)
    (same : v.strands = u.strands) (k : P) {ps : List Pending}
    (safe : ∀ p ∈ ps, Owed m v a p) :
    Move m u (v.setStrand { a with
      steps := a.steps + 1, windows := wins
      frames := { f with point := k } :: fs
      pending := ps }) a.id := by
  simp only [r.mode]
  refine r.cur.finish stage (r.cur.resumeRun ((r.stack stage).here k) ?_) (.none same)
  intro p hp
  exact (safe p hp).move (fun _ z => z) rfl rfl (by simp [Strand.origin, r.frames])

theorem counts (r : RowStart m u a f fs) (data : Built m u a v)
    (c : Counts) (started : c.started = (v.counts f.origin).started)
    (created : c.creations = (v.counts f.origin).creations) (k : P) :
    Move m u ((v.setCounts f.origin c).setStrand
      { a with steps := a.steps + 1, windows := wins, frames := { f with point := k } :: fs }) a.id :=
  r.go ((data.stage r.cur.state.index).counts f.origin c started created) data.strands k

/-- Neither an emission nor a count changes whether the execution ended.
A step that ends the execution therefore lies on no path to an unended
endpoint. -/
theorem emitKeepsEnded (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

theorem setCountsEnded (m : Machine P) (o : StrandId) (c : Counts) :
    (m.setCounts o c).ended = m.ended := rfl

theorem bind (r : RowStart m u a f fs) (data : Built m u a v)
    (entry : P) (args : List (String × Held)) (dests : List Place) (k : P)
    (loc : RowLocal m a f es (.call entry args dests k)) :
    let act : ActId := (f.origin, (v.counts f.origin).acts)
    let entered := ({ v with store := bindArgs v.store act args } : Machine P).emit a.id
      (bindEvents act args)
    let result := entered.setCounts f.origin { v.counts f.origin with acts := (v.counts f.origin).acts + 1 }
    Move m u (result.setStrand { a with
      steps := a.steps + 1, windows := wins
      frames := { point := entry, act, dests, origin := f.origin } :: { f with point := k } :: fs }) a.id := by
  intro act entered result
  obtain ⟨refs, acts⟩ := data.refs.bind act args (by
    intro arg ha p hp
    exact (loc.passing arg.2 (List.mem_map.mpr ⟨arg, ha, rfl⟩) p hp).change r.frame.same.symm)
  have stage := data.stage r.cur.state.index
  have start := stage.store refs (by
    intro b ne
    rw [acts, List.mem_cons] at ne
    by_cases eq : b = act
    · exact .inl (by rw [eq, r.origin])
    · simp [eq] at ne)
  have logged : Stage m u a entered := start.emit r.cur _ (bindChecks _ _ _)
  have same : entered.counts f.origin = v.counts f.origin := by
    unfold entered Machine.emit
    split <;> rfl
  have final : Stage m u a result := logged.counts f.origin _ (by rw [same]) (by rw [same])
  have stack := r.stack final
  refine r.cur.finish final (r.resume ?_) (.none ?_)
  · intro g hg
    rcases List.mem_cons.mp hg with eq | caller
    · subst g
      exact ⟨(stack f List.mem_cons_self).1, rfl, r.frame.above, r.frame.same,
        fun p hp => loc.control p hp, by simp⟩
    · exact stack.here k g caller
  · change entered.strands = u.strands
    unfold entered
    rw [Machine.emit_strands]
    exact data.strands

/-- A self-tail transfer binds the new activation in the running origin,
keeps the result destinations, and owes the releases its row selected and
the drop of the replaced activation. -/
theorem tail (r : RowStart m u a f fs) (data : Built m u a v)
    (entry : P) (args : List (String × Held)) {rel : List (Place × (Owned → List ObjId))}
    {ps : List Pending} (loc : RowLocal m a f es (.tail entry args rel))
    (owed : ∀ p ∈ ps, Owed m u a p ∨ p = .drop f.act) :
    let act : ActId := (f.origin, (v.counts f.origin).acts)
    let entered := ({ v with store := bindArgs v.store act args } : Machine P).emit a.id
      (bindEvents act args)
    let result := entered.setCounts f.origin { v.counts f.origin with acts := (v.counts f.origin).acts + 1 }
    Move m u (result.setStrand { a with
      steps := a.steps + 1, windows := wins
      frames := { point := entry, act, dests := f.dests, origin := f.origin } :: fs
      pending := ps }) a.id := by
  intro act entered result
  obtain ⟨refs, acts⟩ := data.refs.bind act args (by
    intro arg ha p hp
    exact (loc.passing arg.2 (List.mem_map.mpr ⟨arg, ha, rfl⟩) p hp).change r.frame.same.symm)
  have stage := data.stage r.cur.state.index
  have start := stage.store refs (by
    intro b ne
    rw [acts, List.mem_cons] at ne
    by_cases eq : b = act
    · exact .inl (by rw [eq, r.origin])
    · simp [eq] at ne)
  have logged : Stage m u a entered := start.emit r.cur _ (bindChecks _ _ _)
  have same : entered.counts f.origin = v.counts f.origin := by
    unfold entered Machine.emit
    split <;> rfl
  have final : Stage m u a result := logged.counts f.origin _ (by rw [same]) (by rw [same])
  have stack := r.stack final
  refine r.cur.finish final (r.cur.running ?_ r.mode rfl rfl rfl rfl rfl r.cur.ok.result ?_
    (fun d hd o ha hb => r.cur.state.exclusive _ r.cur.mem d hd o ha hb)) (.none ?_)
  · intro g hg
    rcases List.mem_cons.mp hg with eq | caller
    · subst g
      exact ⟨(stack f List.mem_cons_self).1, rfl, r.frame.above, r.frame.same, r.frame.dests, by simp⟩
    · exact stack.tail g caller
  · intro p hp
    rcases owed p hp with old | rfl
    · exact old.move final.zero rfl rfl (by simp [Strand.origin, r.frames])
    · exact r.frame.act
  · change entered.strands = u.strands
    unfold entered
    rw [Machine.emit_strands]
    exact data.strands

theorem spawn (r : RowStart m u a f fs) (data : Built m u a v)
    (entry : P) (args : List (String × Held)) (dest : Option Place) (k : P)
    (walk : Option (Owned → List ObjId))
    (loc : RowLocal m a f es (.start entry args dest k walk))
    (values : ∀ arg ∈ args, ∃ val, arg.2 = .owned val) :
    let child := childId v f.origin
    let started : Strand P :=
      { id := child, frames := [{ point := entry, act := (child, 0), origin := child }], resultTo := dest,
        resultRelease := walk }
    let born := { v with
      store := bindArgs v.store (child, 0) args
      strands := v.strands ++ [started] }
    let result := (born.setCounts f.origin { v.counts f.origin with started := (v.counts f.origin).started + 1 }).emit
      a.id (.start child :: bindEvents (child, 0) args)
    Move m u (result.setStrand { a with
      steps := a.steps + 1, windows := wins
      frames := { f with point := k, children := f.children ++ [child] } :: fs }) a.id := by
  intro child started born result
  obtain ⟨stage, added⟩ := r.cur.spawn (data.stage r.cur.state.index) data.strands
    r.origin entry args dest walk values (fun p eq => loc.control p (by simp [Control.places, eq]))
  refine r.cur.finish stage (r.resume ?_) (added _)
  have stack := r.stack stage
  intro g hg
  rcases List.mem_cons.mp hg with eq | caller
  · subst g
    refine ⟨(stack _ List.mem_cons_self).1, r.frame.act, r.frame.above,
      r.frame.same, r.frame.dests, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with old | fresh
    · exact r.frame.children _ old
    · exact ⟨_, List.mem_singleton.mp fresh⟩
  · exact stack.tail g caller

theorem waiting (r : RowStart m u a f fs) {gs : List (Frame P)}
    (stack : Stack m v a.id gs) (origin : ({ a with frames := gs } : Strand P).origin = f.origin)
    (ids : List StrandId) (cells : List Cell) (next : P)
    (children : ∀ x ∈ ids, ∃ i, x = f.origin ++ [i])
    (targets : ∀ cl ∈ cells, Local m a.id cl.cell)
    (family : cells ≠ [] → ∀ x ∈ ids, Same m a.id x) :
    Resume m u a v { a with steps := a.steps + 1, windows := wins, frames := gs, mode := .joining ids cells next } := by
  refine r.cur.noChange (fun g hg => (stack g hg).1) ?_ (by simp [r.pending])
    rfl rfl rfl rfl
  refine ⟨fun g hg => (stack g hg).2, r.cur.ok.copies, by simp, ?_, r.cur.ok.resultTo,
    r.cur.ok.result, by simp⟩
  intro children' cs k eq
  cases eq
  refine ⟨?_, targets, family⟩
  intro x hx
  obtain ⟨i, hi⟩ := children x hx
  exact ⟨i, hi.trans (congrArg (fun y => y ++ [i]) origin.symm)⟩

theorem join (r : RowStart m u a f fs) (data : Built m u a v) (ids keep : List StrandId)
    (joining : ∀ i ∈ ids, i ∈ f.children) (kept : ∀ i ∈ keep, i ∈ f.children) (next : P) :
    Move m u (v.setStrand { a with
      steps := a.steps + 1, windows := wins
      mode := .joining ids [] next
      frames := { f with children := keep } :: fs }) a.id := by
  have stage := data.stage r.cur.state.index
  refine r.cur.finish stage (r.waiting ?_ rfl _ _ _ ?_ (by simp) (by simp)) (.none data.strands)
  · have stack := r.stack stage
    intro g hg
    rcases List.mem_cons.mp hg with eq | old
    · subst g
      exact ⟨(stack _ List.mem_cons_self).1, r.frame.act, r.frame.above, r.frame.same,
        r.frame.dests, fun i hi => r.frame.children _ (kept i hi)⟩
    · exact stack.tail g old
  · exact fun i hi => r.frame.children i (joining i hi)

theorem overlap {out : List Effect} {accs : List Access}
    (r : RowStart m u a f fs) (data : Built m u a v)
    (entries : List (P × List (String × Held))) (cells : List Cell) (next : P)
    (loc : RowLocal m a f es (.overlap entries cells next))
    (step : applyControl env v { a with steps := a.steps + 1, windows := wins } f fs
      (.overlap entries cells next) accs eff = .next w out)
    (compat : Compatible m w) : Move m u w a.id := by
  let site := (v.counts f.origin).sites
  let before := v.setCounts f.origin { v.counts f.origin with sites := site + 1 }
  have stage : Stage m u a before := (data.stage r.cur.state.index).counts f.origin _ rfl rfl
  have pass : Passes m a.id entries := by
    intro e he arg ha
    exact loc.passing _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨arg, ha, rfl⟩⟩)
  simp only [applyControl] at step
  split at step
  · cases run : startMembers before a.id f.origin site cells a.reach 0 entries with
    | mk state ids =>
      change (let (x, ys) := startMembers before a.id f.origin site cells a.reach 0 entries;
        StrandStep.next ((x.noteLaunch f.origin site f.point).setStrand { a with steps := a.steps + 1, windows := wins, mode := .joining ys cells next })
          eff) = _ at step
      rw [run] at step
      cases step
      obtain ⟨final, children, new⟩ := (r.cur.taken r.pending r.origin cells next site run).2
        compat stage pass
      have final := final.noteLaunch f.origin site f.point
      refine r.cur.finish final (r.waiting (r.cur.stack final) ?_ ids cells next
        (fun x hx => (children x hx).1) ?_ (fun _ x hx => (children x hx).2)) ?_
      · change a.origin = f.origin
        exact r.cur.origin.symm.trans r.origin
      · exact fun cl hc => loc.control _ (List.mem_map.mpr ⟨cl, hc, rfl⟩)
      · intro d hd
        rcases new _ hd with old | fresh
        · left
          change d ∈ v.strands at old
          rw [data.strands] at old
          exact old
        · exact .inr (fresh _ _ (fun _ h => h))
  · cases run : inOrderMembers before f.origin site 0 entries with
    | mk state gs =>
      let bindings (frames : List (Frame P)) :=
        (frames.zip entries).flatMap fun (g, (_, args)) => bindEvents g.act args
      let ks := bindings gs
      change (let (x, ys) := inOrderMembers before f.origin site 0 entries;
        let y := x.emit a.id (bindings ys);
        StrandStep.next ((y.noteLaunch f.origin site f.point).setStrand { a with
          steps := a.steps + 1, windows := wins
          frames := ys ++ { f with point := next } :: fs }) eff) = _ at step
      rw [run] at step
      cases step
      have agrees : Compatible m state := by
        change Compatible m (state.emit a.id ks) at compat
        unfold Machine.emit at compat
        split at compat <;> exact compat
      obtain ⟨strands, _, finish⟩ := r.cur.inOrder r.origin site run
      obtain ⟨batch, frames⟩ := finish agrees stage pass
      have logged := batch.emit r.cur ks (by
        intro k hk
        obtain ⟨⟨g, _, args⟩, _, event⟩ := List.mem_flatMap.mp hk
        exact bindChecks _ g.act args k event)
      have logged := logged.noteLaunch f.origin site f.point
      refine r.cur.finish logged (r.resume ?_) (.none ?_)
      · intro g hg
        rcases List.mem_append.mp hg with born | old
        · obtain ⟨known, frame⟩ := frames g born
          refine ⟨?_, frame⟩
          change Known (state.emit a.id ks) g.origin
          unfold Machine.emit
          split <;> exact known
        · exact (r.stack logged).here next _ old
      · rw [Machine.noteLaunch_strands, Machine.emit_strands, strands]
        exact data.strands

private theorem pop {g : Frame P} {gs : List (Frame P)}
    (r : RowStart m u a f (g :: gs)) (stage : Stage m u a v) (same : v.strands = u.strands) :
    Move m u (v.setStrand { a with steps := a.steps + 1, windows := wins, frames := g :: gs }) a.id :=
  r.cur.finish stage (r.resume (r.stack stage).tail) (.none same)

/-- The last return of a context with no caller completes its strand,
ending its activation where a self-tail transfer began it
(`Machine.lastReturn`); a result it keeps is a value. -/
theorem complete (r : RowStart m u a f []) (data : Built m u a v) (res : Option Held)
    (owned : ∀ val, res = some val → val.targets = none) :
    Move m u ((v.lastReturn a.id f.act).setStrand { a with
      steps := a.steps + 1, windows := wins
      completed := true
      frames := []
      result := res }) a.id := by
  have stage : Stage m u a (v.lastReturn a.id f.act) := by
    rcases Machine.lastReturn_cases v a.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
    · exact data.stage r.cur.state.index
    · have first : Built m u a (v.emit a.id (activationEnd v f.act)) :=
        data.emit _ (scopeNoWrite _ _ _)
      exact (first.stage r.cur.state.index).drop (by
        intro act mem
        cases List.mem_singleton.mp mem
        exact .inl (by rw [r.origin, r.frame.act]))
  refine r.cur.finish stage (r.cur.running (by simp [Stack]) r.mode rfl rfl rfl rfl rfl owned
    (by simp [r.pending]) ?_) (.none ((Machine.lastReturn_strands _ _ _).trans data.strands))
  exact fun d hd o ha hb => r.cur.state.exclusive _ r.cur.mem d hd o ha hb

theorem firstOwned (results : List Owned) :
    ∀ v, results.head?.map Held.owned = some v → v.targets = none := by
  intro v hv
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hv
  rfl

theorem firstOwnedIf (received : Bool) (results : List Owned) :
    ∀ v, (if received = true then results.head?.map Held.owned else none) = some v →
      v.targets = none := by
  intro v hv
  split at hv
  · exact firstOwned results v hv
  · cases hv

/-- A whole-statement context whose results nothing receives keeps them
in a binding of its own last activation, then owes their release and the
drop of that activation. -/
theorem discard (r : RowStart m u a f []) (data : Built m u a v) {walk : Owned → List ObjId}
    {val : Owned} (own : f.act.1 = a.id)
    (write : lifecycleWrite v a.id a.writes (discardedResultPlace f.act) (.owned val) = .ok w) :
    Move m u (w.setStrand { a with
      steps := a.steps + 1, windows := wins
      frames := []
      resultRelease := none
      pending := [.release (discardedResultPlace f.act) walk, .drop f.act] }) a.id := by
  have slot : Local m a.id (discardedResultPlace f.act) := by
    intro act name eq
    change Root.binding f.act "%spawn-result" = .binding act name at eq
    cases eq
    rw [own]
    exact .refl
  have done := data.write slot rfl write
  have stage := done.stage r.cur.state.index
  refine r.cur.finish stage (r.cur.running (by simp [Stack]) r.mode rfl rfl rfl rfl rfl
    r.cur.ok.result ?_ ?_) (.none done.strands)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Writable.admitted (a := { kind := .consume, place := discardedResultPlace f.act })
        slot rfl rfl
    · exact own
  · exact fun d hd o ha hb => r.cur.state.exclusive _ r.cur.mem d hd o ha hb

/-- A return with a caller drops its activation and writes its results,
one to each saved destination. The return of the entry ends the
execution, which an unended endpoint excludes. -/
theorem ret (r : RowStart m u a f fs) (data : Built m u a v) (results : List Owned)
    {out : List Effect} {accs : List Access} (running : w.ended = none)
    (step : applyControl env v { a with steps := a.steps + 1, windows := wins } f fs (.ret results) accs eff = .next w out) :
    Move m u w a.id := by
  simp only [applyControl] at step
  cases fs with
  | nil =>
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals cases step
    all_goals first
      | (rw [emitKeepsEnded] at running; cases running)
      | exact r.discard data (by assumption) (by assumption)
      | exact r.complete data _ (firstOwned results)
      | exact r.complete data _ (firstOwnedIf _ results)
      | exact r.complete data none (fun _ h => by cases h)
  | cons g gs =>
    simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
    generalize hw : writePairs _ _ _ _ = wr at step
    cases wr with
    | error =>
      dsimp only at step
      repeat' split at step
      all_goals cases step
    | ok w' =>
      dsimp only at step
      have eq : w = w'.setStrand { a with steps := a.steps + 1, windows := wins, frames := g :: gs } := by
        repeat' split at step
        all_goals first
          | (cases step; done)
          | (cases step; rfl)
      subst eq
      have first : Built m u a (v.emit a.id (activationEnd v f.act)) :=
        data.emit _ (scopeNoWrite _ _ _)
      have stage : Stage m u a ((v.emit a.id (activationEnd v f.act)).dropActivation f.act) :=
        (first.stage r.cur.state.index).drop (by
          intro act mem
          cases List.mem_singleton.mp mem
          exact .inl (by rw [r.origin, r.frame.act]))
      split at hw
      · obtain ⟨final, same⟩ := stage.pairs r.cur
          (pairsLocal (fun p hp => r.frame.dests p hp) r.cur.ok.copies (ownedPairs _ results)) hw
        exact r.pop final (same.trans first.strands)
      · obtain ⟨final, same⟩ := stage.pairs r.cur (by simp) hw
        exact r.pop final (same.trans first.strands)

theorem scope (r : RowStart m u a f fs) (data : Built m u a v)
    (ends : List String) (rel : List (Place × (Owned → List ObjId))) (k : P)
    (loc : RowLocal m a f es (.scopeExit ends rel k))
    {out : List Effect} {accs : List Access} (step : applyControl env v { a with steps := a.steps + 1, windows := wins } f fs
      (.scopeExit ends rel k) accs eff = .next w out) : Move m u w a.id := by
  let gone := ends.map (Root.binding f.act)
  let log := if gone.isEmpty then v else v.emit a.id [.scopeEnd gone]
  have after : Built m u a log := by
    unfold log
    split
    · exact data
    · exact data.emit _ (by simp [Checks])
  simp only [applyControl] at step
  split at step
  · rename_i ok
    cases step
    rw [r.pending, List.nil_append]
    apply r.owed (after.stage r.cur.state.index) after.strands
    intro x hx
    obtain ⟨⟨p, walk⟩, hp, rfl⟩ := List.mem_map.mp hx
    have admit := List.all_eq_true.mp ok (p, walk) hp
    obtain ⟨⟨q, wq⟩, hq, eq⟩ := List.mem_map.mp hp
    change (a.reached q, wq) = (p, walk) at eq
    have selected := loc.control q (List.mem_map.mpr ⟨(q, wq), hq, rfl⟩)
    have localP : Local m a.id p := by
      rw [← (Prod.mk.inj eq).1]
      exact r.cur.reached selected
    exact Writable.admitted (a := { kind := .consume, place := p }) localP rfl admit
  · cases step

private theorem endedOnly {s : StrandId} {os : List ObjId} {ps : List Pending}
    (run : completeStatement v s os = .ok (t, ps)) :
    ∀ p ∈ ps, ∃ o, p = .endOfLife o none := by
  induction os generalizing v t ps with
  | nil => cases run; simp
  | cons o os ih =>
    simp only [completeStatement] at run
    split at run
    · cases run
    rename_i u pre one
    split at run
    · cases run
    rename_i w post rest
    cases run
    intro p hp
    rcases List.mem_append.mp hp with left | right
    · simp only [endHandle] at one
      split at one
      · cases one
      split at one
      · cases one
      split at one
      · cases one
        exact ⟨o, by simpa using left⟩
      · cases one
        cases left
    · exact ih rest p right

theorem atomicEnd (r : RowStart m u a f fs) (data : Built m u a v)
    {ps : List Pending} (ok : completeStatement v a.id a.holding = .ok (w, ps)) (k : P) :
    Move m u (w.setStrand { a with
      steps := a.steps + 1, windows := wins
      holding := []
      readOnly := false
      frames := { f with point := k } :: fs
      pending := ps ++ a.pending }) a.id := by
  obtain ⟨after, owed⟩ := data.complete ok
  have stage := after.stage r.cur.state.index
  refine r.cur.finish stage (r.cur.running ((r.stack stage).here k) r.mode rfl rfl rfl rfl rfl
    r.cur.ok.result ?_ (by simp)) (.none after.strands)
  intro p hp
  simp only [r.pending, List.append_nil] at hp
  obtain ⟨o, eq⟩ := endedOnly ok p hp
  subst p
  have safe := owed _ hp
  simp only [Owed] at safe
  exact ⟨safe.1, by simp⟩

theorem atomicBegin (r : RowStart m u a f fs) (data : Built m u a v)
    (o : ObjId) (header : Atomic) (k : P) :
    Move m u (v.setStrand { a with steps := a.steps + 1, windows := wins, mode := .atomic o header [] k }) a.id := by
  have stage := data.stage r.cur.state.index
  refine r.cur.finish stage ?_ (.none data.strands)
  refine ⟨rfl, rfl, rfl, r.cur.known stage, ?_, by simp [r.pending], ?_⟩
  · exact ⟨r.cur.ok.frames, r.cur.ok.copies, by simp, by simp, r.cur.ok.resultTo, r.cur.ok.result,
      fun _ _ _ _ eq => by
        cases eq
        exact ⟨by rw [r.frames]; exact List.cons_ne_nil _ _, Nat.zero_le _⟩⟩
  · exact fun d hd o ha hb => r.cur.state.exclusive _ r.cur.mem d hd o ha hb

/-- A waiting host call advances the origin's count of host calls and
keeps, in the strand's mode, the places its row selected, its frame at the
point it resumes at. -/
theorem hostWait (r : RowStart m u a f fs) (data : Built m u a v) (cnt : Counts)
    (started : cnt.started = (v.counts f.origin).started)
    (created : cnt.creations = (v.counts f.origin).creations)
    {ks : List EvKind} (events : ∀ k ∈ ks, Checks (Allowed m u a) k)
    (k : Nat) (dest : Place) (writes : List Place) (pt : P)
    (places : ∀ p ∈ dest :: writes, Local m a.id p) :
    Move m u (((v.setCounts f.origin cnt).emit a.id ks).setStrand
      { a with
        steps := a.steps + 1, windows := wins
        mode := .host k dest writes pt none
        frames := { f with point := pt } :: fs }) a.id := by
  have counted : Stage m u a (v.setCounts f.origin cnt) :=
    (data.stage r.cur.state.index).counts f.origin cnt started created
  have stage := counted.emit r.cur ks events
  have stack := (r.stack stage).here pt
  refine r.cur.finish stage (r.cur.noChange (fun g hg => (stack g hg).1) ?_ (by simp [r.pending])
    rfl rfl rfl rfl) (.none ?_)
  · refine ⟨fun g hg => (stack g hg).2, r.cur.ok.copies, ?_, by simp, r.cur.ok.resultTo,
      r.cur.ok.result, by simp⟩
    intro k' p ws pt' produced eq
    cases eq
    exact ⟨places _ List.mem_cons_self, fun x hx => places x (List.mem_cons_of_mem _ hx), by simp⟩
  · rw [Machine.emit_strands]
    exact data.strands

theorem control {ctl : Control P} {accs : List Access} {out : List Effect}
    (r : RowStart m u a f fs) (data : Built m u a v) (loc : RowLocal m a f es ctl)
    (src : RowSources env u a f es ctl)
    (values : ∀ e args d k walk, ctl = .start e args d k walk →
      ∀ arg ∈ args, ∃ val, arg.2 = .owned val)
    (step : applyControl env v { a with steps := a.steps + 1, windows := wins } f fs ctl accs eff = .next w out)
    (compat : Compatible m w) (running : w.ended = none) : Move m u w a.id := by
  cases ctl with
  | goto k =>
    simp only [applyControl] at step
    cases step
    exact r.go (data.stage r.cur.state.index) data.strands k
  | call e args d k =>
    simp only [applyControl] at step
    cases step
    exact r.bind data e args d k loc
  | ret results => exact r.ret data results running step
  | tail e args rel =>
    simp only [applyControl] at step
    split at step
    · cases step
    split at step
    · cases step
    rename_i admit
    cases step
    generalize hX : List.all _ _ = X at admit
    have yes : X = true := by
      cases X
      · simp at admit
      · rfl
    rw [yes] at hX
    refine r.tail data e args loc ?_
    intro p hp
    simp only [r.pending, List.nil_append] at hp
    rcases List.mem_append.mp hp with mid | last
    · left
      obtain ⟨⟨q, walk⟩, hq, rfl⟩ := List.mem_map.mp mid
      have ok := List.all_eq_true.mp hX _ hq
      obtain ⟨⟨q', wq⟩, hq', eq⟩ := List.mem_map.mp hq
      change (a.reached q', wq) = (q, walk) at eq
      have selected := loc.control q' (List.mem_map.mpr ⟨(q', wq), hq', rfl⟩)
      have localQ : Local m a.id q := by
        rw [← (Prod.mk.inj eq).1]
        exact r.cur.reached selected
      exact Writable.admitted (a := { kind := .consume, place := q }) localQ rfl ok
    · exact .inr (List.mem_singleton.mp last)
  | start e args d k walk =>
    simp only [applyControl] at step
    cases step
    exact r.spawn data e args d k walk loc (values _ _ _ _ _ rfl)
  | join k =>
    simp only [applyControl] at step
    cases step
    exact r.join data f.children [] (fun _ h => h) (by simp) k
  | joinOne dest k =>
    simp only [applyControl] at step
    split at step
    · rename_i i found
      cases step
      refine r.join data [i] (f.children.filter (· != i)) ?_ ?_ k
      · intro x hx
        cases List.mem_singleton.mp hx
        exact List.mem_of_find?_eq_some found
      · exact fun _ h => (List.mem_filter.mp h).1
    · cases step
  | overlap entries cells k => exact r.overlap data entries cells k loc step compat
  | create kind walk val dest k =>
    simp only [applyControl, data.counts] at step
    split at step
    · rename_i after made
      cases step
      have fresh : u.obj? (f.origin, (u.counts f.origin).creations) = none := by
        apply Classical.byContradiction
        intro present
        exact Nat.lt_irrefl _ (r.cur.state.index.objects _ present)
      have created := data.create fresh
        (r.cur.reached (loc.control dest (by simp [Control.places]))) made
      exact r.go (created.created r.cur.state.index) created.strands k
    · cases step
  | share obj dest k =>
    simp only [applyControl] at step
    split at step
    · rename_i after shared
      cases step
      have done := data.share (r.cur.reached (loc.control dest (by simp [Control.places]))) shared
      exact r.go (done.stage r.cur.state.index) done.strands k
    · cases step
  | close handle dest k =>
    simp only [applyControl] at step
    split at step
    · rename_i after ps closed
      cases step
      obtain ⟨done, owed⟩ := data.close
        (r.cur.reached (loc.control handle (by simp [Control.places])))
        (r.cur.reached (loc.control dest (by simp [Control.places]))) closed
      rw [r.pending, List.append_nil]
      exact r.owed (done.stage r.cur.state.index) done.strands k owed
    · cases step
  | scopeExit ends rel k => exact r.scope data ends rel k loc step
  | atomicBegin target header k =>
    simp only [applyControl] at step
    split at step
    · cases step
    split at step
    · rename_i after run
      cases step
      exact r.atomicBegin (data.beginStatements run) target header k
    · cases step
  | atomicEnd k =>
    simp only [applyControl] at step
    split at step
    · rename_i after ps run
      cases step
      exact r.atomicEnd data run k
    · cases step
  | host fn args waits dest writes pt =>
    cases waits with
    | true =>
      simp only [applyControl, ↓reduceIte] at step
      split at step
      · cases step
      · cases step
        exact r.hostWait data _ (by rfl) (by rfl) (by simp [Checks]) _ dest writes pt loc.control
    | false =>
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
      · rename_i x wrote
        split at step
        · rename_i y received
          cases step
          have values : env.inputs.hostValues f.origin (v.counts f.origin).hostCalls writes = true := by
            simpa [Control.receivesValue, data.counts] using src.1
          obtain ⟨outcome, argVals⟩ := hostValue values
          have counted : Stage m u a (v.setCounts f.origin
              { v.counts f.origin with hostCalls := (v.counts f.origin).hostCalls + 1 }) :=
            (data.stage r.cur.state.index).counts f.origin _ rfl rfl
          obtain ⟨args', same₁⟩ := (counted.emit r.cur _ (by simp [Checks])).pairs r.cur
            (pairsLocal (fun p hp => loc.control p (List.mem_cons_of_mem _ hp)) r.cur.ok.copies argVals)
            wrote
          obtain ⟨final, same₂⟩ := args'.write r.cur
            (r.cur.reached (loc.control dest List.mem_cons_self)) outcome received
          exact r.go final (same₂.trans (same₁.trans ((Machine.emit_strands _ _ _).trans data.strands))) pt
        · cases step
  | input dest k =>
    simp only [applyControl] at step
    split at step
    · rename_i after run
      cases step
      have received : (env.inputs.inputValue f.origin (v.counts f.origin).inputs).targets = none :=
        by simpa [Control.receivesValue, data.counts] using src.1
      have done := data.write (r.cur.reached (loc.control dest (by simp [Control.places])))
        received run
      exact r.counts done { v.counts f.origin with inputs := (v.counts f.origin).inputs + 1 }
        (by rw [done.counts, data.counts]) (by rw [done.counts, data.counts]) k
    · cases step
  | endExecution fn args status dest =>
    simp only [applyControl] at step
    split at step
    · cases step
    · cases step
      rw [setCountsEnded, emitKeepsEnded] at running
      cases running

end RowStart

variable {C Q : Type} [Code C P] {c : C} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {last : Machine P}

private theorem rowMove (values : StartArgsAreValues c) (rows : RowsStayLocalIn c env last)
    (taken : StepTaken c env last u a.id) (cur : Current m u a)
    (pending : a.pending = []) (mode : a.mode = .run)
    (step : rowStep c env u { a with steps := a.steps + 1 } = .next v eff)
    (compat : Compatible m v) (running : v.ended = none) : Move m u v a.id := by
  simp only [rowStep] at step
  split at step
  · cases step
  rename_i g gs frames
  split at step
  · cases step
  rename_i store events ctl run
  have r : RowStart m u a g gs := ⟨cur, frames, mode, pending⟩
  have exec : execRow a.reach (Code.rowAt c g.point g.act) u.store [] = .ok store events ctl := run
  have src := rows.1 u a g gs store events ctl taken cur.mem mode pending frames exec
  have loc := RowLocal.ofSources src cur.state.refs (by rw [r.frame.act]; exact r.frame.same)
    cur.ok.copies
  rw [← Machine.afterStampedRow_eq u a.id store events
    (rowStamp c u store { a with steps := a.steps + 1 } g gs ctl)] at step
  refine r.control (Built.stampedRow _ cur.state.refs loc exec) loc src ?_ step compat running
  intro e args d k walk eq
  subst ctl
  exact values g.point g.act a.reach _ _ _ e args d k walk exec

private theorem strandMove (values : StartArgsAreValues c) (rows : RowsStayLocalIn c env last)
    (taken : StepTaken c env last u a.id) (state : State m u)
    (found : u.strand? a.id = some a)
    (active : a.completed = false)
    (step : stepStrand c env u a.id = .next v eff) (compat : Compatible m v)
    (running : v.ended = none) : Move m u v a.id := by
  have cur := currentOfStep state step found active
  obtain ⟨ready, _, fuel⟩ := stepStrand_next_shape step
  cases pending : a.pending with
  | cons p rest =>
    apply cur.pendingStep (eff := eff) pending
    simpa only [stepStrand, ready, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
      pending] using step
  | nil =>
    cases mode : a.mode with
    | run =>
      refine rowMove (eff := eff) values rows taken cur pending mode ?_ compat running
      simpa only [stepStrand, ready, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] using step
    | host k dest writes pt produced =>
      simp only [stepStrand, ready, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] at step
      split at step
      · cases step
      · split at step
        · rename_i after write
          cases step
          simpa only [pending, active] using cur.host mode pending write
        · cases step
    | atomic o h seen k =>
      obtain ⟨framed, bound⟩ := cur.ok.atomic _ _ _ _ mode
      obtain ⟨g, gs, frames⟩ := List.exists_cons_of_ne_nil framed
      have frame := cur.ok.frames g (by rw [frames]; exact List.mem_cons_self)
      refine cur.atomicStep (o := o) (header := h) (seen := seen) (next := k) (eff := eff) pending
        mode ?_ ?_ ?_
      · intro p word act name root
        have source := rows.2.2.1 u a g gs o h seen k p taken cur.mem mode pending frames word
        simp [Machine.guardWordSource, root] at source
      · intro b reads full run x hx
        obtain ⟨before, w, one, rest⟩ := taken
        have path : PassesThrough c env last u := ⟨before, .step _ _ _ (.strand a.id) one rest⟩
        exact cur.state.refs.selected (by rw [frame.act]; exact frame.same) cur.ok.copies
          ((rows.2.2.2 u a g gs o h seen k b reads path cur.mem mode frames
            (Nat.le_antisymm bound (List.getElem?_eq_none_iff.mp full)) run).2 x hx)
      simpa only [stepStrand, ready, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] using step
    | joining ids cells k =>
      simp only [stepStrand, ready, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] at step
      split at step
      · cases step
      rename_i wait
      split at step
      · rename_i reduced first
        split at step
        · rename_i joined second
          cases step
          simpa only [pending, active] using cur.join mode pending wait first second
        · cases step
      · cases step

/-- The host produces a waiting strand's outcome and writes through the
call's arguments at the places the strand's row selected. A host call
waits only outside a member, so the strand starts no join here. -/
private theorem produceMove (rows : RowsStayLocalIn c env last) {s : StrandId}
    (before : Reaches c env (Machine.start c) u) (step : stepAt c env u (.host s) = some v)
    (after : Reaches c env v last) (state : State m u) :
    Move m u v s := by
  have run := step
  simp only [stepAt] at run
  split at run <;> try contradiction
  unfold produceStep at run
  split at run <;> try contradiction
  rename_i a found
  split at run <;> try contradiction
  rename_i k dest writes pt mode
  split at run <;> try contradiction
  rename_i allowed
  have active : a.completed = false := by
    simp only [Bool.and_eq_true] at allowed
    simpa using allowed.1
  have id := idOf found
  subst id
  have values := rows.2.1 u v a k dest writes pt before step after found mode
  obtain ⟨outcome, argVals⟩ := hostValue values
  have cur : Current m u a := by
    refine ⟨state, List.mem_of_find?_eq_some found, active, ?_⟩
    intro d _ _ par
    obtain ⟨ids, cs, nx, joining, _⟩ := par.waiting
    rw [mode] at joining
    cases joining
  obtain ⟨target, places, _⟩ := cur.ok.host _ _ _ _ _ mode
  dsimp only at run
  split at run <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hw : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok x =>
    change (Except.ok (x.markHost u.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    have args := (cur.base.emit _ (by simp [Checks])).pairs (pairsLocal places cur.ok.copies argVals) hw
    have marked := args.mark
    have stage := marked.stage cur.state.index
    let resumed : Strand P :=
      { a with mode := .host k dest writes pt (some (env.inputs.hostOutcome a.origin k)) }
    have ok : StrandOK m resumed := by
      refine ⟨cur.ok.frames, cur.ok.copies, ?_, by simp [resumed], cur.ok.resultTo, cur.ok.result,
        by simp [resumed]⟩
      intro k' p ws pt' produced eq
      cases eq
      exact ⟨target, places, fun val h => by cases h; exact outcome⟩
    have move : Move m u ((x.markHost u.trace.size).setStrand resumed) a.id :=
      cur.finish stage (cur.noChange (b := resumed) (cur.known stage) ok
      (fun p hp => (cur.state.pending a cur.mem p hp).move stage.zero rfl rfl rfl) rfl rfl rfl rfl)
      (.none marked.strands)
    cases run
    exact move.commit [.host]

/-- Where every start passes only values and the steps on the way to an
unended machine named only their frames' places, each of them keeps the
invariants. -/
theorem advancesLocal (values : StartArgsAreValues c) (rows : RowsStayLocalIn c env last)
    (running : last.ended = none) : Advances c env last := by
  intro r u v src before step after state compat
  have unended : v.ended = none := openBefore after running
  cases src with
  | strand s =>
    change stepBy c env u s = some v at step
    have taken : StepTaken c env last u s := ⟨before, v, step, after⟩
    unfold stepBy at step
    cases inner : stepStrand c env u s with
    | next t eff =>
      simp only [inner] at step
      split at step
      · cases step
        obtain ⟨_, ⟨a, found, active⟩, _⟩ := stepStrand_next_shape inner
        have id := idOf found
        subst s
        exact (strandMove values rows taken state found active inner compat unended).commit eff
      · cases step
    | _ => simp [inner] at step
  | host s => exact produceMove rows before step after state
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    cases unended

theorem advances (facts : MemberFacts c env J V den T last) (running : last.ended = none) :
    Advances c env last :=
  advancesLocal facts.values facts.faithful.stayLocal running

end Kernel.Ordinary
