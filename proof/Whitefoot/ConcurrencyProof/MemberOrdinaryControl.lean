import Whitefoot.ConcurrencyProof.MemberOrdinaryLaunch
import Whitefoot.ConcurrencyProof.MemberOrdinaryModes

/-! # Control after a successful row

Keep the pre-row strand for all selections, including a saved return
destination. A call creates a binding in the running origin. A start
creates a distinct context and can send only values. At a taken site
the starter waits for all the strands that inherited its reach.
-/

namespace Kernel.Ordinary

variable {P : Type} {m u v w t : Machine P} {a : Strand P} {f : Frame P}
  {fs : List (Frame P)} {es : List RowEvent} {env : Env} {next : P}
  {eff : List Effect}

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
    (stage : Stage m u a v) (stack : Stack m v a.id gs) :
    Resume m u a v { a with steps := a.steps + 1, frames := gs } := by
  simp only [r.mode, r.pending]
  exact r.cur.resumeRun stage stack (by simp)

theorem go (r : RowStart m u a f fs) (stage : Stage m u a v)
    (same : v.strands = u.strands) (k : P) :
    Move m u (v.setStrand { a with steps := a.steps + 1, frames := { f with point := k } :: fs }) a.id :=
  r.cur.finish stage (r.resume stage ((r.stack stage).here k)) (.none same)

theorem owed (r : RowStart m u a f fs) (stage : Stage m u a v)
    (same : v.strands = u.strands) (k : P) {ps : List Pending}
    (safe : ∀ p ∈ ps, Owed m v a p) :
    Move m u (v.setStrand { a with
      steps := a.steps + 1
      frames := { f with point := k } :: fs
      pending := ps }) a.id := by
  simp only [r.mode]
  exact r.cur.finish stage (r.cur.resumeRun stage ((r.stack stage).here k) safe) (.none same)

theorem counts (r : RowStart m u a f fs) (data : Built m u a v)
    (c : Counts) (started : c.started = (v.counts f.origin).started)
    (created : c.creations = (v.counts f.origin).creations) (k : P) :
    Move m u ((v.setCounts f.origin c).setStrand
      { a with steps := a.steps + 1, frames := { f with point := k } :: fs }) a.id :=
  r.go ((data.stage r.cur.state.index).counts f.origin c started created) data.strands k

theorem ending (r : RowStart m u a f fs) (data : Built m u a v) (status : Held) :
    Move m u (({ v with ended := some status } : Machine P).emit a.id [.ended]) a.id := by
  have body : Built m u a { v with ended := some status } :=
    ⟨data.strands, data.members, data.origins, data.refs, data.acts, data.log,
      data.absent, data.zero, data.live⟩
  have result := body.emit [.ended] (by simp [Checks])
  have unchanged {t : Machine P} (h : Built m u a t) : Move m u t a.id := by
    have stage := h.stage r.cur.state.index
    have resume : Resume m u a t a :=
      r.cur.noChange stage (r.cur.known stage) r.cur.ok (by simp [r.pending])
        rfl rfl rfl rfl (fun _ x => x)
    have move := r.cur.finish stage resume (.none h.strands)
    have eq : t.setStrand a = t := by
      have same : (t.strands.map fun b => if b.id == a.id then a else b) = t.strands := by
        refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
        intro b hb
        split
        · rename_i id
          exact stage.index.unique (stage.keep _ r.cur.mem) hb (beq_iff_eq.mp id).symm
        · rfl
      unfold Machine.setStrand
      rw [same]
    rw [eq] at move
    exact move
  exact unchanged result

theorem bind (r : RowStart m u a f fs) (data : Built m u a v)
    (entry : P) (args : List (String × Held)) (dest : Option Place) (k : P)
    (loc : RowLocal m a f es (.call entry args dest k)) :
    let act : ActId := (f.origin, (v.counts f.origin).acts)
    let entered := ({ v with store := bindArgs v.store act args } : Machine P).emit a.id
      (bindEvents act args)
    let result := entered.setCounts f.origin { v.counts f.origin with acts := (v.counts f.origin).acts + 1 }
    Move m u (result.setStrand { a with
      steps := a.steps + 1
      frames := { point := entry, act, dest, origin := f.origin } :: { f with point := k } :: fs }) a.id := by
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
  refine r.cur.finish final (r.resume final ?_) (.none ?_)
  · intro g hg
    rcases List.mem_cons.mp hg with eq | caller
    · subst g
      refine ⟨(stack f List.mem_cons_self).1, rfl, r.frame.above, r.frame.same, ?_, by simp⟩
      intro p found
      change dest = some p at found
      exact loc.control p (by simp [Control.places, found])
    · exact stack.here k g caller
  · change entered.strands = u.strands
    unfold entered
    rw [Machine.emit_strands]
    exact data.strands

theorem spawn (r : RowStart m u a f fs) (data : Built m u a v)
    (entry : P) (args : List (String × Held)) (dest : Option Place) (k : P)
    (loc : RowLocal m a f es (.start entry args dest k))
    (values : ∀ arg ∈ args, ∃ val, arg.2 = .owned val) :
    let child := childId v f.origin
    let started : Strand P :=
      { id := child, frames := [{ point := entry, act := (child, 0), origin := child }], resultTo := dest }
    let born := { v with
      store := bindArgs v.store (child, 0) args
      strands := v.strands ++ [started] }
    let result := (born.setCounts f.origin { v.counts f.origin with started := (v.counts f.origin).started + 1 }).emit
      a.id (.start child :: bindEvents (child, 0) args)
    Move m u (result.setStrand { a with
      steps := a.steps + 1
      frames := { f with point := k, children := f.children ++ [child] } :: fs }) a.id := by
  intro child started born result
  obtain ⟨stage, added⟩ := r.cur.spawn (data.stage r.cur.state.index) data.strands
    r.origin entry args dest values (fun p eq => loc.control p (by simp [Control.places, eq]))
  refine r.cur.finish stage (r.resume stage ?_) (added _)
  have stack := r.stack stage
  intro g hg
  rcases List.mem_cons.mp hg with eq | caller
  · subst g
    refine ⟨(stack _ List.mem_cons_self).1, r.frame.act, r.frame.above,
      r.frame.same, r.frame.dest, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with old | fresh
    · exact r.frame.children _ old
    · exact ⟨_, List.mem_singleton.mp fresh⟩
  · exact stack.tail g caller

theorem waiting (r : RowStart m u a f fs) (stage : Stage m u a v) {gs : List (Frame P)}
    (stack : Stack m v a.id gs) (origin : ({ a with frames := gs } : Strand P).origin = f.origin)
    (ids : List StrandId) (cells : List Cell) (next : P)
    (children : ∀ x ∈ ids, ∃ i, x = f.origin ++ [i])
    (targets : ∀ cl ∈ cells, Local m a.id cl.cell) :
    Resume m u a v { a with steps := a.steps + 1, frames := gs, mode := .joining ids cells next } := by
  refine r.cur.noChange stage (fun g hg => (stack g hg).1) ?_ (by simp [r.pending])
    rfl rfl rfl rfl (by simp [Mode.begun])
  refine ⟨fun g hg => (stack g hg).2, r.cur.ok.copies, by simp, ?_, r.cur.ok.resultTo, r.cur.ok.result⟩
  intro children' cs k eq
  cases eq
  refine ⟨?_, targets⟩
  intro x hx
  obtain ⟨i, hi⟩ := children x hx
  exact ⟨i, hi.trans (congrArg (fun y => y ++ [i]) origin.symm)⟩

theorem join (r : RowStart m u a f fs) (data : Built m u a v) (ids keep : List StrandId)
    (joining : ∀ i ∈ ids, i ∈ f.children) (kept : ∀ i ∈ keep, i ∈ f.children) (next : P) :
    Move m u (v.setStrand { a with
      steps := a.steps + 1
      mode := .joining ids [] next
      frames := { f with children := keep } :: fs }) a.id := by
  have stage := data.stage r.cur.state.index
  refine r.cur.finish stage (r.waiting stage ?_ rfl _ _ _ ?_ (by simp)) (.none data.strands)
  · have stack := r.stack stage
    intro g hg
    rcases List.mem_cons.mp hg with eq | old
    · subst g
      exact ⟨(stack _ List.mem_cons_self).1, r.frame.act, r.frame.above, r.frame.same,
        r.frame.dest, fun i hi => r.frame.children _ (kept i hi)⟩
    · exact stack.tail g old
  · exact fun i hi => r.frame.children i (joining i hi)

theorem overlap {out : List Effect} {accs : List Access}
    (r : RowStart m u a f fs) (data : Built m u a v)
    (entries : List (P × List (String × Held))) (cells : List Cell) (next : P)
    (loc : RowLocal m a f es (.overlap entries cells next))
    (step : applyControl env v { a with steps := a.steps + 1 } f fs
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
        StrandStep.next (x.setStrand { a with steps := a.steps + 1, mode := .joining ys cells next })
          eff) = _ at step
      rw [run] at step
      cases step
      obtain ⟨final, children, new⟩ := (r.cur.taken r.pending r.origin cells next site run).2
        compat stage pass
      refine r.cur.finish final (r.waiting final (r.cur.stack final) ?_ ids cells next
        children ?_) ?_
      · change a.origin = f.origin
        exact r.cur.origin.symm.trans r.origin
      · exact fun cl hc => loc.control _ (List.mem_map.mpr ⟨cl, hc, rfl⟩)
      · intro d hd
        rcases new _ hd with old | fresh
        · left
          change d ∈ v.strands at old
          rw [data.strands] at old
          exact old
        · exact .inr (fresh _ (fun _ h => h))
  · cases run : inOrderMembers before f.origin site 0 entries with
    | mk state gs =>
      let bindings (frames : List (Frame P)) :=
        (frames.zip entries).flatMap fun (g, (_, args)) => bindEvents g.act args
      let ks := bindings gs
      change (let (x, ys) := inOrderMembers before f.origin site 0 entries;
        let y := x.emit a.id (bindings ys);
        StrandStep.next (y.setStrand { a with
          steps := a.steps + 1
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
      refine r.cur.finish logged (r.resume logged ?_) (.none ?_)
      · intro g hg
        rcases List.mem_append.mp hg with born | old
        · obtain ⟨known, frame⟩ := frames g born
          refine ⟨?_, frame⟩
          unfold Machine.emit
          split <;> exact known
        · exact (r.stack logged).here next _ old
      · rw [Machine.emit_strands, strands]
        exact data.strands

private theorem receive (r : RowStart m u a f fs) (stage : Stage m u a v)
    {p : Place} {val : Owned} (loc : Local m a.id p)
    (ok : lifecycleWrite v a.id a.writes (a.reached p) (.owned val) = .ok w) :
    Stage m u a w ∧ w.strands = v.strands := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i s defined put
    cases ok
    obtain ⟨refs, acts⟩ := stage.refs.put put (by
      rintro _ _ eq
      cases eq
      exact .owned _ _ _)
    have same := stage.store refs (by rw [acts]; exact fun _ ne => (ne Iff.rfl).elim)
    have writable : Writable m u a (a.reached p) :=
      Writable.admitted (a := { kind := .write, place := a.reached p })
        (r.cur.reached loc) rfl (Bool.and_eq_true_iff.mp defined).2
    refine ⟨same.emit r.cur _ ?_, Machine.emit_strands _ _ _⟩
    cases hp : (a.reached p).path <;>
      simp [EvKind.ofWrite, RowEvent.ofWrite, Held.targets, hp, RowEvent.toEvKind, Checks, Issued, writable]
  · cases ok

private theorem pop {g : Frame P} {gs : List (Frame P)}
    (r : RowStart m u a f (g :: gs)) (stage : Stage m u a v) (same : v.strands = u.strands) :
    Move m u (v.setStrand { a with steps := a.steps + 1, frames := g :: gs }) a.id :=
  r.cur.finish stage (r.resume stage (r.stack stage).tail) (.none same)

theorem ret (r : RowStart m u a f fs) (data : Built m u a v) (result : Option Owned)
    {out : List Effect} {accs : List Access}
    (step : applyControl env v { a with steps := a.steps + 1 } f fs (.ret result) accs eff = .next w out) :
    Move m u w a.id := by
  simp only [applyControl] at step
  split at step
  · cases step
  split at step
  · cases step
    exact r.ending data _
  split at step
  · cases step
  split at step
  · cases step
  cases fs with
  | nil =>
    dsimp only at step
    cases step
    have stage := data.stage r.cur.state.index
    refine r.cur.finish stage (r.cur.running (by simp [Stack]) r.mode rfl rfl rfl rfl rfl ?_
      (by simp [r.pending]) ?_ ?_) (.none data.strands)
    · intro val found
      split at found
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
        rfl
      · cases found
    · exact fun _ h => r.cur.holder stage r.cur.mem (.inl h)
    · exact fun d hd o ha hb => r.cur.state.exclusive _ r.cur.mem d hd o ha hb
  | cons g gs =>
    let logged := v.emit a.id (activationEnd v.store f.act)
    let dropped := { logged with store := logged.store.dropActivation f.act }
    have first : Built m u a logged := data.emit _ (scopeNoWrite _ _ _)
    have stage : Stage m u a dropped :=
      (first.stage r.cur.state.index).drop (acts := [f.act]) (by
        intro act mem
        have eq := List.mem_singleton.mp mem
        exact .inl (by rw [eq, r.origin, r.frame.act]))
    dsimp only at step
    cases dest : f.dest with
    | none =>
      cases result <;> simp only [dest] at step <;> cases step <;> exact r.pop stage first.strands
    | some p =>
      cases result with
      | none =>
        simp only [dest] at step
        cases step
        exact r.pop stage first.strands
      | some val =>
        simp only [dest] at step
        split at step
        · rename_i after write
          cases step
          obtain ⟨final, same⟩ := r.receive (val := val) stage (r.frame.dest p dest) write
          exact r.pop final (same.trans first.strands)
        · cases step

theorem scope (r : RowStart m u a f fs) (data : Built m u a v)
    (ends : List Root) (rel : List (Place × (Owned → List ObjId))) (k : P)
    (loc : RowLocal m a f es (.scopeExit ends rel k))
    {out : List Effect} {accs : List Access} (step : applyControl env v { a with steps := a.steps + 1 } f fs
      (.scopeExit ends rel k) accs eff = .next w out) : Move m u w a.id := by
  let log := if ends.isEmpty then v else v.emit a.id [.scopeEnd ends]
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
    have selected := loc.control q (List.mem_append_right _
      (List.mem_map.mpr ⟨(q, wq), hq, rfl⟩))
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
      steps := a.steps + 1
      holding := []
      readOnly := false
      frames := { f with point := k } :: fs
      pending := ps ++ a.pending }) a.id := by
  obtain ⟨after, owed⟩ := data.complete ok
  have stage := after.stage r.cur.state.index
  refine r.cur.finish stage (r.cur.running ((r.stack stage).here k) r.mode rfl rfl rfl rfl rfl
    r.cur.ok.result ?_ (by simp) (by simp)) (.none after.strands)
  intro p hp
  simp only [r.pending, List.append_nil] at hp
  obtain ⟨o, eq⟩ := endedOnly ok p hp
  subst p
  have safe := owed _ hp
  simp only [Owed] at safe
  exact ⟨safe.1, by simp⟩

theorem atomicBegin (r : RowStart m u a f fs) (data : Built m u a v)
    (o : ObjId) (header : Atomic) (k : P) (active : u.liveRoot o (.state o) = true) :
    Move m u (v.setStrand { a with steps := a.steps + 1, mode := .atomic o header [] k }) a.id := by
  have stage := data.stage r.cur.state.index
  refine r.cur.finish stage ?_ (.none data.strands)
  refine ⟨rfl, rfl, rfl, r.cur.known stage, ?_, by simp [r.pending], ?_, ?_⟩
  · exact ⟨r.cur.ok.frames, r.cur.ok.copies, by simp, by simp, r.cur.ok.resultTo, r.cur.ok.result⟩
  · intro q held
    rcases held with own | begun
    · exact r.cur.holder stage r.cur.mem (.inl own)
    · have eq : o = q := by simpa [Mode.begun] using begun
      subst q
      cases look : u.obj? o with
      | none => simp [Machine.liveRoot, look] at active
      | some ob =>
        simp [Machine.liveRoot, look] at active
        apply data.live o ⟨ob, look, active.1.2⟩
        rintro ⟨b, found, zero⟩
        cases Option.some.inj (look.symm.trans found)
        exact (Nat.ne_of_gt active.2) zero
  · exact fun d hd o ha hb => r.cur.state.exclusive _ r.cur.mem d hd o ha hb

theorem host (r : RowStart m u a f fs) (data : Built m u a v) (dest : Place) (k : P)
    (loc : Local m a.id dest) :
    let updated := (v.emit a.id [.hostCall]).setCounts f.origin
      { v.counts f.origin with hostCalls := (v.counts f.origin).hostCalls + 1 }
    Move m u (updated.setStrand { a with steps := a.steps + 1, mode := .host dest k }) a.id := by
  intro updated
  have logged := data.emit [.hostCall] (by simp [Checks])
  have same : (v.emit a.id [.hostCall]).counts f.origin = v.counts f.origin := by
    unfold Machine.emit
    split <;> rfl
  have stage : Stage m u a updated :=
    (logged.stage r.cur.state.index).counts f.origin _ (by rw [same]) (by rw [same])
  refine r.cur.finish stage (r.cur.noChange stage (r.cur.known stage) ?_ (by simp [r.pending])
    rfl rfl rfl rfl (by simp [Mode.begun])) (.none logged.strands)
  refine ⟨r.cur.ok.frames, r.cur.ok.copies, ?_, by simp, r.cur.ok.resultTo, r.cur.ok.result⟩
  intro p j eq
  cases eq
  exact loc

theorem control {ctl : Control P} {accs : List Access} {out : List Effect}
    (r : RowStart m u a f fs) (data : Built m u a v) (loc : RowLocal m a f es ctl)
    (src : RowSources env u a f es ctl)
    (values : ∀ e args d k, ctl = .start e args d k → ∀ arg ∈ args, ∃ val, arg.2 = .owned val)
    (step : applyControl env v { a with steps := a.steps + 1 } f fs ctl accs eff = .next w out)
    (compat : Compatible m w) : Move m u w a.id := by
  cases ctl with
  | goto k =>
    simp only [applyControl] at step
    cases step
    exact r.go (data.stage r.cur.state.index) data.strands k
  | call e args d k =>
    simp only [applyControl] at step
    cases step
    exact r.bind data e args d k loc
  | ret result => exact r.ret data result step
  | start e args d k =>
    simp only [applyControl] at step
    cases step
    exact r.spawn data e args d k loc (values _ _ _ _ rfl)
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
      have selected := src.2.2.2.1
      simp only [Control.handleSelected] at selected
      exact r.atomicBegin (data.beginStatement run) target header k selected.2
    · cases step
  | atomicEnd k =>
    simp only [applyControl] at step
    split at step
    · rename_i after ps run
      cases step
      exact r.atomicEnd data run k
    · cases step
  | host dest k =>
    simp only [applyControl] at step
    split at step
    · cases step
    · cases step
      exact r.host data dest k (loc.control dest (by simp [Control.places]))
  | hostNow dest k =>
    simp only [applyControl] at step
    split at step
    · rename_i after run
      cases step
      have received : (env.inputs.hostOutcome f.origin (v.counts f.origin).hostCalls).targets = none :=
        by simpa [Control.receivesValue, data.counts] using src.1
      have logged := data.emit [.hostNow accs] (by simp [Checks])
      have done := logged.write (r.cur.reached (loc.control dest (by simp [Control.places])))
        received run
      exact r.counts done { v.counts f.origin with hostCalls := (v.counts f.origin).hostCalls + 1 }
        (by rw [done.counts, data.counts]) (by rw [done.counts, data.counts]) k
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
  | endExecution status =>
    simp only [applyControl] at step
    cases step
    exact r.ending data status

end RowStart

variable {C Q : Type} [Code C P] {c : C} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : Place → Owned → Prop} {last : Machine P}

private theorem rowMove (facts : MemberFacts c env J V den T last)
    (taken : StepTaken c env last u a.id) (cur : Current m u a)
    (pending : a.pending = []) (mode : a.mode = .run)
    (step : rowStep c env u { a with steps := a.steps + 1 } = .next v eff)
    (compat : Compatible m v) : Move m u v a.id := by
  simp only [rowStep] at step
  split at step
  · cases step
  rename_i g gs frames
  split at step
  · cases step
  rename_i store events ctl run
  have r : RowStart m u a g gs := ⟨cur, frames, mode, pending⟩
  have exec : execRow a.reach (Code.rowAt c g.point g.act) u.store [] = .ok store events ctl := run
  have src := facts.faithful.stayLocal.1 u a g gs store events ctl taken cur.mem mode pending frames exec
  have loc := RowLocal.ofSources src cur.state.refs (by rw [r.frame.act]; exact r.frame.same)
    cur.ok.copies
  refine r.control (Built.row cur.state.refs loc exec) loc src ?_ step compat
  intro e args d k eq
  subst ctl
  exact facts.values g.point g.act a.reach _ _ _ e args d k exec

private theorem strandMove (facts : MemberFacts c env J V den T last)
    (taken : StepTaken c env last u a.id) (state : State m u)
    (counted : HandlesCountedIn u) (found : u.strand? a.id = some a)
    (active : a.completed = false)
    (step : stepStrand c env u a.id = .next v eff) (compat : Compatible m v) : Move m u v a.id := by
  have cur := currentOfStep state counted step found active
  obtain ⟨running, _, fuel⟩ := stepStrand_next_shape step
  cases pending : a.pending with
  | cons p rest =>
    apply cur.pendingStep (eff := eff) pending
    simpa only [stepStrand, running, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
      pending] using step
  | nil =>
    cases mode : a.mode with
    | run =>
      refine rowMove (eff := eff) facts taken cur pending mode ?_ compat
      simpa only [stepStrand, running, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] using step
    | host dest k =>
      simp only [stepStrand, running, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] at step
      split at step
      · rename_i after write
        cases step
        have value := facts.faithful.stayLocal.2.1 u a dest k taken cur.mem mode pending
        simpa only [pending, active] using cur.host mode pending value write
      · cases step
    | atomic o h seen k =>
      refine cur.atomicStep (eff := eff) mode pending ?_
      simpa only [stepStrand, running, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] using step
    | joining ids cells k =>
      simp only [stepStrand, running, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
        pending, mode] at step
      split at step
      · cases step
      rename_i ready
      split at step
      · rename_i reduced first
        split at step
        · rename_i joined second
          cases step
          simpa only [pending, active] using cur.join mode pending ready first second
        · cases step
      · cases step

theorem advances (facts : MemberFacts c env J V den T last) : Advances c env last := by
  intro r u v s before step after state compat
  have taken : StepTaken c env last u s := ⟨before, v, step, after⟩
  have counted := facts.faithful.counted u ⟨before, .step _ _ _ _ step after⟩
  unfold stepBy at step
  cases inner : stepStrand c env u s with
  | next t eff =>
    simp only [inner] at step
    split at step
    · cases step
      obtain ⟨_, ⟨a, found, active⟩, _⟩ := stepStrand_next_shape inner
      have id := idOf found
      subst s
      exact (strandMove facts taken state counted found active inner compat).commit eff
    · cases step
  | _ => simp [inner] at step

end Kernel.Ordinary
