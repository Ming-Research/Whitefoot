module

public import Whitefoot.ConcurrencyProof.MemberLineage.Rows
public import Whitefoot.ConcurrencyProof.FrameStep

/-! # Calls and returns

Calls and self-tail transfers use the next activation number of the
running origin. A transfer queues the replaced activation for release.
A return with a caller drops the top frame and writes its results in order.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff : List Effect}

def resumeWith (st : Strand P) (fs : List (Frame P)) : Strand P :=
  { running st with frames := fs }

theorem resumed (st : Strand P) (fs : List (Frame P)) : Continues st (resumeWith st fs) :=
  ⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩

theorem Sound.resumed (h : Sound m st) (live : st.completed = false)
    (g : Growth m n) (stack : Stack n st.id (f :: fs)) :
    Sound n (resumeWith st (f :: fs)) := by
  refine ⟨g.reserved h.used, fun e he => g.owner (h.windowOwners e he), h.result, h.redirects, h.within, h.empty, stack,
    by simp [resumeWith], ?_, ?_, ?_, ?_, ?_⟩
  · intro done
    exact False.elim (Bool.false_ne_true (live.symm.trans done))
  · simp [Queue, resumeWith, Lineage.running]
  all_goals simp [resumeWith, Lineage.running]

theorem Stack.nextAct {s : StrandId} (stack : Stack m s fs) (o : StrandId) :
    (o, (m.counts o).acts) ∉ fs.map Frame.act := by
  intro mem
  obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
  have ok := stack.frame _ hg
  have lt := ok.number
  rw [← ok.origin, eq] at lt
  exact Nat.lt_irrefl _ lt

theorem Sound.withPending (h : Sound m st) {ps : List Pending} (frames : st.frames = f :: fs)
    (queue : Queue st.origin (st.frames.map Frame.act) ps) :
    Sound m { st with pending := ps } :=
  ⟨h.used, h.windowOwners, h.result, h.redirects, h.within, h.empty, h.stack, by simp [frames], h.finished,
   queue, h.host, h.atomic, h.joining⟩

theorem Executing.enter (r : Executing c env last m n u st f fs ctl)
    (entry : P) (args : List (String × Held)) (dests : List Place) (rest : List (Frame P))
    (ps : List Pending) (argsOk : Args f.origin args)
    (destOk : ∀ p ∈ dests, Local f.origin p) (callers : Stack m st.id rest)
    (queue : Queue f.origin ((f.origin, (u.counts f.origin).acts) :: rest.map Frame.act) ps)
    (run : let counts := u.counts f.origin
           let a := (f.origin, counts.acts)
           let v := { u with store := bindArgs u.store a args }
           let w := v.emit st.id (bindEvents a args)
           let top : Frame P := { point := entry, act := a, dests, origin := f.origin }
           n = commit ((w.setCounts f.origin { counts with acts := counts.acts + 1 }).setStrand
             { resumeWith st (top :: rest) with pending := ps }) eff) :
    Advance c env last m n st.id := by
  let o := f.origin
  let counts := u.counts o
  let a : ActId := (o, counts.acts)
  let v : Machine P := { u with store := bindArgs u.store a args }
  let w := v.emit st.id (bindEvents a args)
  let top : Frame P := { point := entry, act := a, dests, origin := o }
  let t := { resumeWith st (top :: rest) with pending := ps }
  change n = commit ((w.setCounts o { counts with acts := counts.acts + 1 }).setStrand t) eff at run
  have q : Quiet Any st.origin [] v w :=
    .emit _ _ _ (bindKinds _ _ argsOk (.inl r.origin.symm))
  have pre := r.quiet.store r.turn.state.roots
  have init := bind (a := a) pre.1 argsOk
  have post := q.store init.1
  have upd : Update m n t [] := by
    refine ⟨?_, r.turn.present, by simp⟩
    rw [run]
    simp only [commit, Machine.setStrand, Machine.setCounts, q.strands, v,
      r.quiet.strands, List.append_nil]
  have countsAt : ∀ x, n.counts x =
      if x = o then { counts with acts := counts.acts + 1 } else m.counts x := by
    intro x
    rw [run]
    change (w.setCounts o _).counts x = _
    rw [countsSet, q.count]
    change (if x = o then _ else u.counts x) = _
    rw [r.quiet.count]
  have g : Growth m n := by
    apply upd.growth
    · intro x
      rw [countsAt]
      split
      · subst x; simp [counts, r.quiet.count]
      · exact Nat.le_refl _
    · intro x
      rw [countsAt]
      split
      · subst x; simp [counts, r.quiet.count]
      · exact Nat.le_refl _
  have acts : n.store.acts = a :: m.store.acts := by
    rw [run]
    change w.store.acts = _
    rw [post.2]
    change (bindArgs u.store a args).acts = _
    rw [init.2, pre.2]
  have keep : ∀ x, Survives m n x := by
    intro x b _ hb
    rw [acts]
    exact List.mem_cons_of_mem _ hb
  have frame : FrameAt n st.id top := by
    refine ⟨g.owner r.stack.head.owner, rfl, ?_, ?_, ?_, by simp [top]⟩
    · change counts.acts < (n.counts o).acts
      simp [countsAt]
    · rw [acts]; exact List.mem_cons_self
    · exact destOk
  have fresh : a ∉ rest.map Frame.act := by
    unfold a counts
    rw [r.quiet.count]
    exact callers.nextAct o
  have sound : Sound n t :=
    (r.turn.ok.resumed r.turn.live g ((callers.move g (keep _)).cons frame fresh)).withPending rfl queue
  have members : n.members = m.members := by
    rw [run]
    exact q.members.trans r.quiet.members
  refine r.turn.finish upd ⟨rfl, rfl, fun h => h, fun _ => rfl, rfl⟩
    (fun d hd => by rw [members]; exact hd) g
    (by rw [run]; exact post.1) sound (fun _ _ _ => keep _) (.none members) ?_
  have trace : Trace Any st.origin [] m n := by
    rw [run]
    exact r.quiet.trace.trans ((Trace.same (m := u) (n := v) rfl).trans q.trace)
  have changed : Changes m n st.origin [] := by
    rw [r.origin]
    exact .call acts
  exact ⟨[], trace, changed, by simp, by simp [Clear]⟩

theorem Executing.call {entry pt : P} {args : List (String × Held)} {dests : List Place}
    (r : Executing c env last m n u st f fs (.call entry args dests pt))
    (run : Yields n (applyControl env u (running st) f fs (.call entry args dests pt) accs eff)) :
    Advance c env last m n st.id := by
  refine r.enter (eff := eff) entry args dests _ [] ?_ r.operands.places (r.stack.point pt)
    (by simp [Queue]) run
  intro d hd
  exact r.operands.args _ (List.mem_map.mpr ⟨d, hd, rfl⟩)

theorem Executing.tail {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    (r : Executing c env last m n u st f fs (.tail entry args rel))
    (run : Yields n (applyControl env u (running st) f fs (.tail entry args rel) accs eff)) :
    Advance c env last m n st.id := by
  simp only [applyControl] at run
  split at run
  · cases run
  split at run
  · cases run
  -- The pending work is the step's own, read off `run`: the strand's
  -- (none, as it runs), the releases the transfer owes, and the drop of the
  -- replaced activation.
  refine r.enter (eff := eff) entry args f.dests fs _ ?_ r.stack.head.dest r.stack.tail ?_ run
  · intro d hd
    exact r.operands.args _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  · apply Queue.append
    · apply Queue.append
      · intro p hp
        simp [running] at hp
      · intro p hp
        obtain ⟨⟨q, walk⟩, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨⟨a, w⟩, ha, eq⟩ := List.mem_map.mp hq
        cases eq
        exact (r.operands.places a (List.mem_map.mpr ⟨_, ha, rfl⟩)).redirect r.safe
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      refine ⟨r.stack.head.origin, ?_⟩
      rw [r.quiet.count]
      intro mem
      rcases List.mem_cons.mp mem with eq | later
      · exact r.stack.nextAct f.origin (List.mem_cons.mpr (.inl eq.symm))
      · exact (List.nodup_cons.mp r.stack.nodup).1 later

theorem Turn.notEnded (d : Turn c env last m n st) (openEnd : last.ended = none) :
    n.ended = none := openOfReaches d.after openEnd

theorem endedImpossible {value : List Held} {s : StrandId} {ks : List EvKind}
    (openEnd : n.ended = none)
    (run : n = commit (({ u with ended := some value } : Machine P).emit s ks) eff) : False := by
  rw [run] at openEnd
  unfold Machine.emit at openEnd
  split at openEnd <;> cases openEnd

def popped (u : Machine P) (s : StrandId) (a : ActId) : Machine P :=
  (u.emit s (activationEnd u a)).dropActivation a

/-- The only new key that a boundary can contribute is the activation
of the frame immediately below the receiver. Filtering old keys cannot
change their ownership. -/
theorem Executing.windowOwners (r : Executing c env last m n u st f fs ctl)
    (b : Option WindowBoundary) :
    ∀ e ∈ (windowStrand (running st) fs ctl b).windows, Owner m st.id e.1.1 := by
  have old := r.turn.ok.windowOwners
  cases b with
  | none => cases fs <;> cases ctl <;> exact old
  | some boundary =>
    cases fs with
    | nil => cases ctl <;> exact old
    | cons receiver rest =>
      have filtered : ∀ e ∈ st.windows.filter (·.1 != boundary.caller), Owner m st.id e.1.1 :=
        fun e mem => old e (List.mem_filter.mp mem).1
      cases rest with
      | nil => cases ctl <;> first | exact old | exact filtered
      | cons parent tail =>
        have parentOwn := r.stack.tail.tail.head.act
        have push (pending : List (ActId × List WindowExtent))
            (kept : ∀ e ∈ pending, Owner m st.id e.1.1) :
            ∀ e ∈ (if receiver.origin != parent.origin || boundary.changes.isEmpty ||
                st.attempt.any (fun a => !a.localAct parent.act) then pending
              else (parent.act, mergeExtents ((pending.lookup parent.act).getD []) boundary.changes) ::
                pending.filter (·.1 != parent.act)), Owner m st.id e.1.1 := by
          split
          · exact kept
          · intro e mem
            rcases List.mem_cons.mp mem with rfl | rest
            · exact parentOwn
            · exact kept e (List.mem_filter.mp rest).1
        cases ctl <;> first | exact old | exact push _ old | exact push _ filtered

theorem Executing.pop (ws : List (ActId × List WindowExtent)) {g : Frame P} {w : Machine P}
    (r : Executing c env last m n u st f (g :: fs) ctl)
    (owners : ∀ e ∈ ws, Owner m st.id e.1.1)
    (q : Quiet Any st.origin [] (popped u st.id f.act) w)
    (eq : n = commit (w.setStrand { resumeWith st (g :: fs) with windows := ws }) eff) :
    Advance c env last m n st.id := by
  let v := u.emit st.id (activationEnd u f.act)
  have first : Quiet Any st.origin [] m v :=
    r.quiet.trans (.emit _ _ _ (scopeKinds _ _ (.inl (r.stack.head.origin.trans r.origin.symm))))
  have pre := first.store r.turn.state.roots
  have post := q.store (pre.1.drop f.act)
  have upd : Update m n { resumeWith st (g :: fs) with windows := ws } [] := by
    refine ⟨?_, r.turn.present, by simp⟩
    rw [eq]
    simp only [commit, Machine.setStrand, q.strands, List.append_nil]
    change (v.strands.map _) = _
    rw [first.strands]
  have counts : ∀ x, n.counts x = m.counts x := by
    intro x
    rw [eq]
    exact (q.count x).trans (first.count x)
  have growth := upd.growth (fun x => by simp [counts]) (fun x => by simp [counts])
  have members : n.members = m.members := by
    rw [eq]
    exact q.members.trans first.members
  have keep : ∀ a, a ≠ f.act → (a ∈ m.store.acts ↔ a ∈ n.store.acts) := by
    intro a ne
    rw [eq]
    change _ ↔ a ∈ w.store.acts
    rw [post.2]
    change _ ↔ a ∈ (v.store.dropActivation f.act).acts
    simp [Store.dropActivation, pre.2, ne]
  have stack := r.stack.pop growth (fun a ne => (keep a ne).mp)
  refine r.turn.finish upd ⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩ (fun d hd => by rw [members]; exact hd) growth
    (by rw [eq]; exact post.1) ((r.turn.ok.resumed r.turn.live growth stack).withWindows ws
      (fun e he => growth.owner (owners e he)))
    (fun _ live ne => survivesPop r.stack.head.act r.turn.present live.present ne keep)
    (.none members) ?_
  have trace : Trace Any st.origin [] m n := by
    rw [eq]
    exact first.trace.trans ((Trace.same (m := v) (n := popped u st.id f.act) rfl).trans q.trace)
  have changed : Changes m n st.origin [] := by
    rw [r.origin]
    exact .pop r.stack.head.origin keep
  exact ⟨[], trace, changed, by simp, by simp [Clear]⟩

theorem Edit.complete (h : Sound m st) (res : Option Held)
    (owned : ∀ v, res = some v → v.targets = none) :
    Edit m st { running st with completed := true, frames := [], result := res } := by
  refine ⟨⟨rfl, rfl, by simp, fun _ => rfl, rfl⟩, h.used, h.windowOwners, ⟨h.result.1, owned⟩,
    h.redirects, h.within, h.empty, ⟨by simp, by simp⟩, by simp, by simp, ?_, ?_, ?_, ?_⟩
  all_goals simp [running, Queue]

/-- A completed strand at a later machine: no frame, nothing owed, its first
result kept. -/
theorem Sound.completed (h : Sound m st) (g : Growth m n) (res : Option Held)
    (owned : ∀ v, res = some v → v.targets = none) :
    Sound n { Lineage.running st with completed := true, frames := [], result := res } := by
  refine ⟨g.reserved h.used, fun e he => g.owner (h.windowOwners e he), ⟨h.result.1, owned⟩, h.redirects, h.within, h.empty,
    ⟨by simp, by simp⟩, by simp, by simp, ?_, ?_, ?_, ?_⟩
  all_goals simp [Lineage.running, Queue]

/-- A last return completes the strand. Where a self-tail transfer began the
running activation, the return ends it, as `Executing.pop` ends a callee's
(`Machine.lastReturn`). -/
theorem Executing.lastRet {res : Option Held}
    (r : Executing c env last m n u st f [] ctl)
    (owned : ∀ v, res = some v → v.targets = none)
    (eq : n = commit ((u.lastReturn st.id f.act).setStrand
      { running st with completed := true, frames := [], result := res }) eff) :
    Advance c env last m n st.id := by
  have edit := Edit.complete r.turn.ok res owned
  rcases Machine.lastReturn_cases u st.id f.act with ⟨_, same⟩ | ⟨_, dropped⟩
  · rw [same] at eq
    exact r.turn.quiet r.quiet edit eq
  rw [dropped] at eq
  let v := u.emit st.id (activationEnd u f.act)
  have first : Quiet Any st.origin [] m v :=
    r.quiet.trans (.emit _ _ _ (scopeKinds _ _ (.inl (r.stack.head.origin.trans r.origin.symm))))
  have pre := first.store r.turn.state.roots
  have post := pre.1.drop f.act
  have upd : Update m n { running st with completed := true, frames := [], result := res } [] := by
    refine ⟨?_, r.turn.present, by simp⟩
    rw [eq]
    simp only [commit, Machine.setStrand, List.append_nil]
    change (v.strands.map _) = _
    rw [first.strands]
  have counts : ∀ x, n.counts x = m.counts x := by
    intro x
    rw [eq]
    exact first.count x
  have growth := upd.growth (fun x => by simp [counts]) (fun x => by simp [counts])
  have members : n.members = m.members := by
    rw [eq]
    exact first.members
  have keep : ∀ a, a ≠ f.act → (a ∈ m.store.acts ↔ a ∈ n.store.acts) := by
    intro a ne
    rw [eq]
    change _ ↔ a ∈ (v.store.dropActivation f.act).acts
    simp [Store.dropActivation, pre.2, ne]
  refine r.turn.finish upd edit.same (fun d hd => by rw [members]; exact hd) growth
    (by rw [eq]; exact post) (r.turn.ok.completed growth res owned)
    (fun _ live ne => survivesPop r.stack.head.act r.turn.present live.present ne keep)
    (.none members) ?_
  have trace : Trace Any st.origin [] m n := by
    rw [eq]
    exact first.trace.trans (Trace.same (m := v) (n := v.dropActivation f.act) rfl)
  have changed : Changes m n st.origin [] := by
    rw [r.origin]
    exact .pop r.stack.head.origin keep
  exact ⟨[], trace, changed, by simp, by simp [Clear]⟩

/-- The first of a return's results, as the completed strand keeps it, holds
no reference. -/
theorem firstOwned (results : List Owned) :
    ∀ v, results.head?.map Held.owned = some v → v.targets = none := by
  intro v hv
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hv
  rfl

/-- The same where no destination may receive it. -/
theorem firstOwnedIf (received : Bool) (results : List Owned) :
    ∀ v, (if received = true then results.head?.map Held.owned else none) = some v →
      v.targets = none := by
  intro v hv
  split at hv
  · exact firstOwned results v hv
  · cases hv

theorem ownedPairs (ps : List Place) (vs : List Owned) :
    ∀ pair ∈ ps.zip (vs.map Held.owned), pair.2.targets = none := by
  induction ps generalizing vs with
  | nil => simp
  | cons p ps ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      intro pair mem
      change pair ∈ (p, Held.owned v) :: ps.zip (vs.map Held.owned) at mem
      rcases List.mem_cons.mp mem with rfl | tail
      · rfl
      · exact ih vs _ tail

private theorem discardedResultLocal (o : StrandId) (act : ActId) (origin : act.1 = o) :
    Local o (discardedResultPlace act) := by
  intro a name eq
  change Root.binding act "%spawn-result" = .binding a name at eq
  cases eq
  rw [origin]
  exact self _

theorem Executing.discardResult {results : List Owned} {walk : Owned → List ObjId}
    {v : Owned} {w : Machine P}
    (r : Executing c env last m n u st f [] (.ret results)) (origin : f.act.1 = st.id)
    (write : lifecycleWrite u st.id st.writes (discardedResultPlace f.act) (.owned v) = .ok w)
    (eq : n = commit (w.setStrand { running st with
      frames := []
      resultRelease := none
      pending := [.release (discardedResultPlace f.act) walk, .drop f.act] }) eff) :
    Advance c env last m n st.id := by
  have localSlot := discardedResultLocal st.origin f.act (r.stack.head.origin.trans r.origin.symm)
  have q := r.quiet.trans (Quiet.write (.inl localSlot) rfl write)
  refine r.turn.quiet q ?_ eq
  have ok := r.turn.ok
  refine ⟨⟨rfl, rfl, id, fun _ => rfl, rfl⟩, ok.used, ok.windowOwners, ok.result, ok.redirects, ok.within,
    ok.empty, ⟨by simp, by simp⟩, ?_, by simp, ?_, by simp [running], by simp [running], by simp [running]⟩
  · exact fun _ _ => ⟨[.release (discardedResultPlace f.act) walk], f.act, rfl⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact discardedResultLocal st.id f.act origin
    · exact ⟨origin, by simp⟩

/-- The machine after consuming the temporary result, before publication
or retirement. The reads are the actual ordered reads of the final test. -/
def guardCut (w : Machine P) (s : StrandId) (a : GuardAttempt P) (reads : List Access) :=
  ({ w with store := w.store.setRoot a.result none } : Machine P).emit s (a.resultEvents reads)

theorem guardCut_roots {w : Machine P} (s : StrandId) (a : GuardAttempt P) (reads : List Access)
    (h : Roots w.store) :
    Roots (guardCut w s a reads).store ∧ (guardCut w s a reads).store.acts = w.store.acts := by
  rw [guardCut, Machine.emit_store]
  exact ⟨h.set (fun _ eq => by cases eq), rfl⟩

/-- Only completed members with empty queues disappear at a retry. -/
theorem retired_member {a : GuardAttempt P} {s : StrandId} {t : Strand P}
    (ready : a.canRetire m s = true) (mem : t ∈ m.strands) (gone : a.child t.id = true) :
    t.member = true ∧ t.completed = true ∧ t.pending = [] := by
  have clean : m.strands.any a.usesPrivate = false := by
    simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
    exact ready.2
  have ok : a.usesPrivate t = false := by
    cases hit : a.usesPrivate t with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (clean.symm.trans
        (List.any_eq_true.mpr ⟨t, mem, hit⟩)))
  simpa [GuardAttempt.usesPrivate, gone, and_assoc] using ok

section Retirement

variable {a : GuardAttempt P} {s x o : StrandId}

/-- A retry preserves exactly the member entries outside the private
subtree. Earlier histories still refer to the unfiltered list. -/
theorem taken_retire {k : MemberKey} :
    Taken (a.retire m) x k ↔ Taken m x k ∧ a.child x = false := by
  change ((x, k) ∈ m.members.filter (fun e => !a.child e.1) ∧ k.taken = true) ↔ _
  rw [List.mem_filter]
  constructor
  · rintro ⟨⟨mem, keep⟩, tk⟩
    exact ⟨⟨mem, tk⟩, by simpa using keep⟩
  · rintro ⟨⟨mem, tk⟩, keep⟩
    exact ⟨⟨mem, by simp [keep]⟩, tk⟩

theorem present_retire : Present (a.retire m) x ↔ Present m x ∧ a.child x = false := by
  cases child : a.child x <;> simp [Present, StepWalk.strand_retire, child]

theorem active_retire (ready : a.canRetire m s = true) :
    Active (a.retire m) x ↔ Active m x := by
  cases child : a.child x with
  | false => simp [Active, StepWalk.strand_retire, child]
  | true =>
    have absent : ¬ Active m x := by
      rintro ⟨t, get, live⟩
      have gone : a.child t.id = true := by rw [foundId get, child]
      have done := (retired_member ready (List.mem_of_find?_eq_some get) gone).2.1
      exact Bool.false_ne_true (live.symm.trans done)
    exact iff_of_false (by simp [Active, StepWalk.strand_retire, child]) absent

theorem Owner.retire (h : Owner m s o) (outside : a.child o = false) :
    Owner (a.retire m) s o :=
  ⟨FrameStep.reserved_retire h.used outside, h.under,
    fun y hy => h.longest y (present_retire.mp hy).1⟩

theorem FrameAt.retire (h : FrameAt m s f) (ready : a.canRetire m x = true)
    (kept : ∀ y ∈ f.children, a.child y = false) : FrameAt (a.retire m) s f := by
  have outside : a.localAct f.act = false := by
    have clean : m.store.acts.any a.localAct = false := by
      simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
      exact ready.1.2
    cases hit : a.localAct f.act with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (clean.symm.trans
        (List.any_eq_true.mpr ⟨_, h.live, hit⟩)))
  have old : FrameStep.Allocated m f.act := by
    unfold FrameStep.Allocated
    rw [h.origin]
    exact ⟨h.number, h.owner.used⟩
  have number := (FrameStep.allocated_retire old outside).1
  rw [h.origin] at number
  have origin : a.child f.origin = false := by
    simp only [GuardAttempt.localAct, Bool.or_eq_false_iff, h.origin] at outside
    exact outside.1
  exact ⟨h.owner.retire origin, h.origin, number, h.live, h.dest, fun y hy =>
    ⟨present_retire.mpr ⟨(h.children y hy).1, kept y hy⟩, (h.children y hy).2⟩⟩

/-- A different surviving strand cannot own a private origin, nor can
one of its immediate children be private. In either case its id and the
first private edge are prefixes of the same path. -/
theorem Owner.outsideAttempt {y : StrandId} (h : Owner m y o)
    (issuer : Owner m s a.origin) (hs : Present m s) (hy : Present m y)
    (diff : y ≠ s) (kept : a.child y = false)
    (below : o <+: x) (depth : x.length ≤ o.length + 1) : a.child x = false := by
  cases hit : a.child x with
  | false => rfl
  | true =>
    obtain ⟨i, bound, edge⟩ := (StepWalk.child_iff a x).mp hit
    have len := lengthLe edge
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    have root : a.origin <+: o :=
      shorter (chain (List.prefix_append a.origin [i]) edge) below (by omega)
    have sy := h.longest s hs (chain issuer.under root)
    by_cases le : y.length ≤ a.origin.length
    · exact False.elim (diff (equal (issuer.longest y hy (shorter h.under root le)) (lengthLe sy)))
    · have pre := shorter edge (chain h.under below)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      exact False.elim (Bool.false_ne_true (kept.symm.trans
        ((StepWalk.child_iff a y).mpr ⟨i, bound, pre⟩)))

theorem Sound.retireOther (h : Sound m st) (ready : a.canRetire m s = true)
    (issuer : Owner m s a.origin) (hs : Present m s) (hy : Present m st.id)
    (diff : st.id ≠ s) (kept : a.child st.id = false) : Sound (a.retire m) st := by
  have children : ∀ o y, Owner m st.id o → Child m o y → a.child y = false := by
    rintro o y owner ⟨_, i, rfl⟩
    exact owner.outsideAttempt issuer hs hy diff kept (List.prefix_append o [i]) (by simp)
  refine ⟨FrameStep.reserved_retire h.used kept, ?_, h.result, h.redirects, h.within,
    h.empty, ⟨h.stack.nodup, ?_⟩, h.draining, h.finished, h.pending, h.host, h.atomic, ?_⟩
  · intro e mem
    have owner := h.windowOwners e mem
    exact owner.retire (owner.outsideAttempt issuer hs hy diff kept (self _) (by omega))
  · intro f mem
    have frame := h.stack.frame f mem
    exact frame.retire ready fun y hy => children _ _ frame.owner (frame.children y hy)
  · intro js cells next mode
    obtain ⟨kids, localCells⟩ := h.joining js cells next mode
    refine ⟨?_, localCells⟩
    intro y mem
    have kid := kids y mem
    exact ⟨present_retire.mpr ⟨kid.1, children _ _ h.owner kid⟩, kid.2⟩

/-- At a guard return, lookup and member keys are restricted by the
same predicate. This is the cut before installing the returning context.
It need not itself be reachable by a separate machine step. -/
structure Retained (m v : Machine P) (keep : StrandId → Prop) : Prop where
  lookup : ∀ x t, v.strand? x = some t ↔ m.strand? x = some t ∧ keep x
  keys : ∀ x k, (x, k) ∈ v.members ↔ (x, k) ∈ m.members ∧ keep x
  reserved : ∀ x, Reserved m x → keep x → Reserved v x
  positive : (∀ x, 0 < (m.counts x).acts) → ∀ x, 0 < (v.counts x).acts
  live : ∀ x, Active m x → keep x

section Return

variable {v : Machine P} {keep : StrandId → Prop} {t : Strand P}

theorem Retained.all (strands : v.strands = m.strands) (keys : v.members = m.members)
    (counts : ∀ o, v.counts o = m.counts o) : Retained m v (fun _ => True) := by
  refine ⟨fun x y => by simp [Machine.strand?, strands], fun _ _ => by simp [keys],
    ?_, fun pos x => by rw [counts]; exact pos x, fun _ _ => trivial⟩
  intro x used _ o i pre
  rw [counts]
  exact used o i pre

theorem Retained.retry (h : Retained m v (fun _ => True))
    (ready : a.canRetire v s = true) : Retained m (a.retire v) (fun x => a.child x = false) := by
  refine ⟨?_, ?_, fun x old outside => FrameStep.reserved_retire (h.reserved x old trivial) outside,
    ?_, ?_⟩
  · intro x y
    rw [StepWalk.strand_retire]
    cases hit : a.child x <;> simp [h.lookup]
  · intro x k
    change ((x, k) ∈ v.members.filter (fun d => !a.child d.1)) ↔ _
    simp [h.keys]
  · intro pos x
    have base : 0 < a.base.acts := by
      simp only [GuardAttempt.canRetire, Bool.and_eq_true, decide_eq_true_eq] at ready
      exact ready.1.1.1.1.2
    rw [StepWalk.counts_retire]
    split
    · exact Nat.zero_lt_one
    · split
      · exact base
      · exact h.positive pos x
  · rintro x ⟨y, get, live⟩
    have active : Active v x := ⟨y, (h.lookup x y).mpr ⟨get, trivial⟩, live⟩
    exact (present_retire.mp ((active_retire ready).mpr active).present).2

/-- A context cannot acquire a member key by returning. All surviving
members keep their actual launch and unfinished members keep the very
same parent suspended, even if unrelated records disappeared. -/
theorem Turn.afterReturn (d : Turn c env last m n st)
    (ctx : st.member = false) (cut : Retained m v keep) (upd : Update v n t [])
    (id : t.id = st.id) (context : t.member = false)
    (members : n.members = v.members) (counts : ∀ x, n.counts x = v.counts x)
    (roots : Roots n.store) (here : Sound n t)
    (others : ∀ y : Strand P, v.strand? y.id = some y → y.id ≠ t.id → Sound n y) :
    State c env last n := by
  have lookup : ∀ x y, n.strand? x = some y →
      ∃ z, m.strand? x = some z ∧ keep x ∧ y.member = z.member := by
    intro x y get
    rcases upd.classify get with rfl | ⟨old, _⟩ | bad
    · rw [foundId get] at id
      rw [id]
      exact ⟨st, d.get, cut.live _ ⟨_, d.get, d.live⟩, context.trans ctx.symm⟩
    · obtain ⟨old, stays⟩ := (cut.lookup _ _).mp old
      exact ⟨_, old, stays, rfl⟩
    · cases bad
  have key : ∀ x k, (x, k) ∈ n.members ↔ (x, k) ∈ m.members ∧ keep x := by
    rw [members]
    exact cut.keys
  have oldMember : ∀ x y, m.strand? x = some y → y.member = true → x ≠ t.id := by
    intro x y get marked eq
    rw [eq, id, d.get] at get
    cases Option.some.inj get
    simp [ctx] at marked
  refine ⟨roots, fun x => by rw [counts]; exact cut.positive d.state.positive x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y get
    rcases upd.classify get with rfl | ⟨old, diff⟩ | bad
    · exact here
    · exact others y old diff
    · cases bad
  · intro x k mem o i pre
    obtain ⟨old, kept⟩ := (key x k).mp mem
    rw [counts]
    exact cut.reserved x (d.state.records x k old) kept o i pre
  · intro x k tk
    obtain ⟨old, kept⟩ := (key x k).mp tk.1
    obtain ⟨y, get, mem⟩ := d.state.taken x k ⟨old, tk.2⟩
    exact ⟨y, upd.other ((cut.lookup _ _).mpr ⟨get, kept⟩) (oldMember x y get mem), mem⟩
  · intro y get mem
    obtain ⟨z, old, kept, same⟩ := lookup _ _ get
    obtain ⟨k, record, tk⟩ := d.state.marked z (lookupSelf old) (same.symm.trans mem)
    rw [foundId old] at record
    exact ⟨k, (key _ _).mpr ⟨record, kept⟩, tk⟩
  · rintro y get non x ⟨w, found⟩ pre
    obtain ⟨z, old, _, same⟩ := lookup _ _ get
    obtain ⟨p, was, _, mark⟩ := lookup _ _ found
    rw [← foundId old] at pre
    obtain ⟨q, hq, ok⟩ := d.state.contexts z (lookupSelf old) (same.symm.trans non) x ⟨p, was⟩ pre
    cases Option.some.inj (hq.symm.trans was)
    exact ⟨w, found, mark.trans ok⟩
  · intro y get live k tk
    obtain ⟨old, kept⟩ := (key _ _).mp tk.1
    obtain ⟨z, was, mem⟩ := d.state.taken _ _ ⟨old, tk.2⟩
    have current := upd.other ((cut.lookup _ _).mpr ⟨was, kept⟩) (oldMember _ _ was mem)
    obtain rfl := Option.some.inj (current.symm.trans get)
    obtain ⟨b, occ, starts, path, p, js, wait⟩ := d.state.launch _ was live _ ⟨old, tk.2⟩
    have stays := cut.live _ (show Active m p.id from ⟨p, wait.atParent, wait.active⟩)
    have diff : p.id ≠ t.id := by
      rw [id]
      intro eq
      have parent := wait.atParent
      rw [eq, d.get] at parent
      cases Option.some.inj parent
      exact d.clear _ _ _ wait.mode wait.pending _ wait.listed ⟨_, was, live⟩
    have held := upd.other ((cut.lookup _ _).mpr ⟨wait.atParent, stays⟩) diff
    rw [foundId wait.lookup] at held
    refine ⟨b, occ, starts, append path (d.follow (.refl _)), p, js, wait.ofLookup held ?_ mem (.refl _)⟩
    intro w hw l record
    have parent := others p ((cut.lookup _ _).mpr ⟨wait.atParent, stays⟩) diff
    obtain ⟨sibling, found⟩ := ((parent.joining _ _ _ wait.mode).1 w hw).1
    obtain ⟨_, _, survives, _⟩ := lookup _ _ found
    exact (key w l).mpr ⟨record, survives⟩

/-- Saved frame metadata comes from the reservation. The live activation
and its number will instead be recovered from the returning stack. -/
structure Saved (m : Machine P) (a : GuardAttempt P) : Prop where
  head : ∃ f fs, a.frames = f :: fs ∧ a.origin = f.origin
  outside : ∀ f ∈ a.frames, a.child f.origin = false
  origin : ∀ f ∈ a.frames, f.act.1 = f.origin
  dest : ∀ f ∈ a.frames, ∀ p ∈ f.dests, Local f.origin p
  children : ∀ f ∈ a.frames, ∀ y ∈ f.children, Child m f.origin y ∧ a.child y = false

theorem Saved.retain (saved : Saved m a)
    (kept : ∀ y, Present m y → a.child y = false → Present n y) : Saved n a := by
  refine ⟨saved.head, saved.outside, saved.origin, saved.dest, ?_⟩
  intro f hf y hy
  obtain ⟨kid, outside⟩ := saved.children f hf y hy
  exact ⟨⟨kept y kid.1 outside, kid.2⟩, outside⟩

/-- A suspended caller still owns its saved origins, even when a
different context returns and retires its private descendants. -/
structure SavedBy (m : Machine P) (s : StrandId) (a : GuardAttempt P) : Prop where
  saved : Saved m a
  owns : ∀ f ∈ a.frames, Owner m s f.origin

def Reservations (m : Machine P) : Prop :=
  ∀ t : Strand P, m.strand? t.id = some t → ∀ a, t.attempt = some a → SavedBy m t.id a

theorem SavedBy.move (h : SavedBy m s a) (g : Growth m n) : SavedBy n s a :=
  ⟨h.saved.retain (fun y hy _ => g.present y hy), fun f hf => g.owner (h.owns f hf)⟩

theorem Reservations.update (h : Reservations m) (upd : Update m n t [])
    (clear : t.attempt = none) (g : Growth m n) : Reservations n := by
  intro y get b active
  rcases upd.classify get with rfl | ⟨old, _⟩ | bad
  · cases clear.symm.trans active
  · exact (h y old b active).move g
  · cases bad

theorem Reservations.retry (h : Reservations m) (issuer : Owner m s a.origin)
    (hs : Present m s) (g : Growth m v) (upd : Update (a.retire v) n t [])
    (id : t.id = s) (clear : t.attempt = none) (install : Growth (a.retire v) n)
    (same : v.strands = m.strands) : Reservations n := by
  intro y found b active
  have previous : (a.retire v).strand? y.id = some y ∧ y.id ≠ t.id := by
    rcases upd.classify found with rfl | old | bad
    · cases clear.symm.trans active
    · exact old
    · cases bad
  obtain ⟨get, ne⟩ := previous
  have kept := (present_retire.mp (show Present (a.retire v) y.id from ⟨_, get⟩)).2
  rw [StepWalk.strand_retire, kept] at get
  have prior : m.strand? y.id = some y := by
    unfold Machine.strand?
    rw [← same]
    exact get
  have diff : y.id ≠ s := by rw [← id]; exact ne
  refine SavedBy.move (m := a.retire v) ?_ install
  have old := (h y prior b active).move g
  have outside := fun (f : Frame P) (hf : f ∈ b.frames) {z : StrandId} => (old.owns f hf).outsideAttempt (x := z) (g.owner issuer)
    (g.present s hs) (show Present v y.id from ⟨_, get⟩) diff kept
  refine ⟨?_, fun f hf => (old.owns f hf).retire (outside f hf (self _) (by omega))⟩
  refine ⟨old.saved.head, old.saved.outside, old.saved.origin, old.saved.dest, ?_⟩
  intro f hf x hx
  obtain ⟨kid, before⟩ := old.saved.children f hf x hx
  obtain ⟨present, i, rfl⟩ := kid
  exact ⟨⟨present_retire.mpr ⟨present, outside f hf (List.prefix_append _ [i]) (by simp)⟩,
    i, rfl⟩, before⟩

theorem Saved.fromStep (state : State c env last m) (get : m.strand? st.id = some st)
    (step : AttemptFrom m st t) (active : t.attempt = some a) :
    st.attempt = some a ∨ SavedBy m st.id a := by
  rcases step a active with old | ⟨frames, _, base, _, g, gs, head, _, origin⟩
  · exact .inl old
  right
  have stack : Stack m st.id a.frames := frames ▸ (state.sound st get).stack
  refine ⟨?_, fun f hf => (stack.frame f hf).owner⟩
  have outside : ∀ y, Reserved m y → a.child y = false := by
    intro y used
    cases hit : a.child y with
    | false => rfl
    | true =>
      obtain ⟨i, bound, pre⟩ := (StepWalk.child_iff a y).mp hit
      rw [base] at bound
      exact False.elim (Nat.not_lt_of_ge bound (used a.origin i pre))
  refine ⟨⟨g, gs, head, origin⟩, fun f hf => outside _ (stack.frame f hf).owner.used,
    fun f hf => (stack.frame f hf).origin,
    fun f hf => (stack.frame f hf).dest, ?_⟩
  intro f hf y hy
  have kid := (stack.frame f hf).children y hy
  exact ⟨kid, outside y (state.used kid.1)⟩

theorem Saved.restore (saved : Saved m a) (growth : Growth m v)
    (stack : Stack v s fs) (acts : fs.map Frame.act = a.frames.map Frame.act)
    (ready : a.canRetire v s = true) : Stack (a.retire v) s a.frames := by
  refine ⟨acts ▸ stack.nodup, ?_⟩
  intro g mem
  have occurs : g.act ∈ fs.map Frame.act := by
    rw [acts]
    exact List.mem_map.mpr ⟨g, mem, rfl⟩
  obtain ⟨h, hh, same⟩ := List.mem_map.mp occurs
  have old := stack.frame h hh
  have origin := saved.origin g mem
  have eq : h.origin = g.origin := old.origin.symm.trans ((congrArg Prod.fst same).trans origin)
  have frame : FrameAt v s g := by
    refine ⟨eq ▸ old.owner, origin, ?_, same ▸ old.live, saved.dest g mem, ?_⟩
    · rw [← same, ← eq]
      exact old.number
    · exact fun y hy => growth.child (saved.children g mem y hy).1
  exact frame.retire ready fun y hy => (saved.children g mem y hy).2

def retryCaller (st : Strand P) (a : GuardAttempt P) (ws : List (ActId × List WindowExtent))
    (states : Option (List (Option Held))) (turn : Option Nat) : Strand P :=
  { resumeWith st a.frames with
    windows := a.survivingWindows ws
    attempt := none
    mode := .atomic a.target a.header [] a.entry
    holding := []
    readOnly := false
    waitStates := states
    waitTurn := turn }

theorem Sound.retryCaller {ws : List (ActId × List WindowExtent)}
    {states : Option (List (Option Held))} {turn : Option Nat}
    (ok : Sound m st) (live : st.completed = false) (ctx : st.member = false)
    (saved : Saved m a) (growth : Growth m v) (ready : a.canRetire v st.id = true)
    (stack : Stack (a.retire v) st.id a.frames)
    (owners : ∀ e ∈ ws, Owner m st.id e.1.1) :
    Sound (a.retire v) (Lineage.retryCaller st a ws states turn) := by
  have kept : a.child st.id = false := by
    simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
    exact ready.1.1.1.2
  obtain ⟨g, gs, frames, _⟩ := saved.head
  refine ⟨FrameStep.reserved_retire (growth.reserved ok.used) kept,
    ?_, ok.result, ok.redirects,
    ok.within, ?_, stack, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    change e ∈ ws.filter (fun e => !a.localAct e.1) at he
    obtain ⟨mem, outside⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true', GuardAttempt.localAct, Bool.or_eq_false_iff] at outside
    exact (growth.owner (owners e mem)).retire outside.1
  · exact fun _ => rfl
  · simp [Lineage.retryCaller, resumeWith, frames]
  · intro done
    exact False.elim (Bool.false_ne_true (live.symm.trans done))
  · simp [Queue, Lineage.retryCaller, resumeWith, Lineage.running]
  · intro _ _ _ _ _ mode
    cases mode
  · intro _ _ _ _ mode
    cases mode
    exact ⟨ctx, Nat.zero_le _⟩
  · intro _ _ _ mode
    cases mode

theorem Executing.installRetry {ws : List (ActId × List WindowExtent)}
    {states : Option (List (Option Held))} {turn : Option Nat}
    (r : Executing c env last m n u st f fs ctl)
    (prior : Reservations m) (ctx : st.member = false) (issuer : Owner m st.id a.origin)
    (saved : Saved m a) (matched : fs.map Frame.act = a.frames.map Frame.act)
    (owners : ∀ e ∈ ws, Owner m st.id e.1.1)
    (strands : v.strands = m.strands) (keys : v.members = m.members)
    (counts : ∀ x, v.counts x = m.counts x) (roots : Roots v.store)
    (acts : v.store.acts = (m.store.dropActivation f.act).acts)
    (ready : a.canRetire v st.id = true)
    (eq : n = commit ((a.retire v).setStrand (retryCaller st a ws states turn)) eff) :
    State c env last n ∧ Reservations n := by
  let t := retryCaller st a ws states turn
  have id : t.id = st.id := rfl
  have all := Retained.all strands keys counts
  have cut := all.retry ready
  have upd : Update (a.retire v) n t [] := by
    refine ⟨by rw [eq]; simp [commit, Machine.setStrand, t], ?_, by simp⟩
    rw [id]
    exact ⟨_, (cut.lookup _ _).mpr ⟨r.turn.get, cut.live _ ⟨_, r.turn.get, r.turn.live⟩⟩⟩
  have growth : Growth m v := by
    refine ⟨fun x => by simp [counts], fun x => by simp [counts], ?_, ?_⟩
    · rintro x ⟨z, hz⟩
      exact ⟨_, (all.lookup _ _).mpr ⟨hz, trivial⟩⟩
    · rintro x _ ⟨z, hz⟩
      exact ⟨_, ((all.lookup _ _).mp hz).1⟩
  have keep : ∀ b, b ≠ f.act → (b ∈ m.store.acts ↔ b ∈ v.store.acts) := by
    intro b ne
    simp [acts, Store.dropActivation, ne]
  have install := upd.growth (fun _ => by rw [eq]; exact Nat.le_refl _)
    (fun _ => by rw [eq]; exact Nat.le_refl _)
  have poppedStack := r.stack.pop growth fun b ne => (keep b ne).mp
  have restored := saved.restore growth poppedStack matched ready
  have resume : Sound (a.retire v) t :=
    r.turn.ok.retryCaller r.turn.live ctx saved growth ready restored owners
  have here := resume.move install fun _ _ _ live => by rw [eq]; exact live
  refine ⟨?_, prior.retry issuer r.turn.present growth upd id rfl install strands⟩
  refine r.turn.afterReturn ctx cut upd id ctx (by subst n; rfl) (fun _ => by subst n; rfl)
    (by rw [eq]; exact roots) here ?_
  intro y get diff
  rw [id] at diff
  obtain ⟨old, kept⟩ := (cut.lookup _ _).mp get
  have ok := (r.turn.state.sound y old).move growth fun _ =>
    survivesPop r.stack.head.act r.turn.present ⟨_, old⟩ diff keep
  have survivor := ok.retireOther ready (growth.owner issuer) (growth.present _ r.turn.present)
    (growth.present _ ⟨_, old⟩) diff kept
  exact survivor.move install fun _ _ _ live => by rw [eq]; exact live

end Return

end Retirement

/-- The return that decides an attempt. This records the exact destination
writes and the surviving caller before the two different counter updates. -/
structure GuardReturn (env : Env) (n u : Machine P) (st : Strand P) (f : Frame P)
    (fs : List (Frame P)) (results : List Owned) (eff : List Effect)
    (ws : List (ActId × List WindowExtent)) (w : Machine P) (a : GuardAttempt P) : Prop where
  active : st.attempt = some a
  context : st.member = false
  acts : fs.map Frame.act = a.frames.map Frame.act
  origins : fs.map Frame.origin = a.frames.map Frame.origin
  delivered : f.dests.any (fun d => d.root == a.result) = true
  writes : writePairs (popped u st.id f.act) st.id st.writes
    (if !f.dests.isEmpty then (f.dests.map st.reached).zip (results.map Held.owned) else []) = .ok w
  decision : ∃ answer reads, evalTest st.holding (a.header.test []) w.store [] = .ok (answer, reads) ∧
    Yields n (settleGuard env.inputs.sharedOrder eff (guardCut w st.id a reads)
      { resumeWith st fs with windows := ws } a answer)

/-- Publishing the guard result pops the callee without moving the
caller's window entries or changing any other strand's stack. -/
theorem Executing.publish {g : Frame P} {v : Machine P}
    (r : Executing c env last m n u st f (g :: fs) ctl)
    (prior : Reservations m) (ctx : st.member = false) (ws : List (ActId × List WindowExtent))
    (owners : ∀ e ∈ ws, Owner m st.id e.1.1)
    (strands : v.strands = m.strands) (keys : v.members = m.members)
    (counts : ∀ x, v.counts x = m.counts x) (roots : Roots v.store)
    (acts : v.store.acts = (m.store.dropActivation f.act).acts)
    (ro : Bool)
    (eq : n = commit (v.setStrand { resumeWith st (g :: fs) with
      windows := ws
      attempt := none
      readOnly := ro }) eff) : State c env last n ∧ Reservations n := by
  let t := { resumeWith st (g :: fs) with windows := ws, attempt := none, readOnly := ro }
  have upd : Update m n t [] := by
    refine ⟨?_, r.turn.present, by simp⟩
    rw [eq]
    simp only [commit, Machine.setStrand, strands, List.append_nil, t]
  have same : ∀ x, n.counts x = m.counts x := by
    intro x
    rw [eq]
    exact counts x
  have growth := upd.growth (fun x => by simp [same]) (fun x => by simp [same])
  have keep : ∀ a, a ≠ f.act → (a ∈ m.store.acts ↔ a ∈ n.store.acts) := by
    intro a ne
    rw [eq]
    change _ ↔ a ∈ v.store.acts
    simp [acts, Store.dropActivation, ne]
  have stack := r.stack.pop growth (fun a ne => (keep a ne).mp)
  have h := (r.turn.ok.resumed r.turn.live growth stack).withWindows ws
    (fun e he => growth.owner (owners e he))
  have here : Sound n t :=
    ⟨h.used, h.windowOwners, h.result, h.redirects, h.within, h.empty, h.stack,
      h.draining, h.finished, h.pending, h.host, h.atomic, h.joining⟩
  refine ⟨?_, prior.update upd rfl growth⟩
  refine r.turn.afterReturn ctx (Retained.all (v := m) rfl rfl (fun _ => rfl)) upd rfl ctx
    (by rw [eq]; exact keys) same (by rw [eq]; exact roots) here ?_
  intro y get diff
  exact (r.turn.state.sound y get).move growth fun _ =>
    survivesPop r.stack.head.act r.turn.present ⟨_, get⟩ diff keep

/-- Reduce the lineage invariant at an actual deciding return to the
strand-local obligations. No trace or access independence is needed
to account for keys, counts, or waiting parents. -/
theorem Executing.guardState {g : Frame P} {results : List Owned} {ws : List (ActId × List WindowExtent)}
    {w : Machine P} {a : GuardAttempt P}
    (r : Executing c env last m n u st f (g :: fs) (.ret results))
    (prior : Reservations m) (returned : GuardReturn env n u st f (g :: fs) results eff ws w a)
    (q : Quiet Any st.origin [] (popped u st.id f.act) w)
    (owners : ∀ e ∈ ws, Owner m st.id e.1.1)
    (saved : Saved m a) :
    State c env last n ∧ Reservations n := by
  have issuer : Owner m st.id a.origin := by
    obtain ⟨h, hs, frames, origin⟩ := saved.head
    have same := returned.origins
    rw [frames, List.map_cons, List.map_cons] at same
    rw [origin, ← (List.cons.inj same).1]
    exact r.stack.tail.head.owner
  have first : Quiet Any st.origin [] m (u.emit st.id (activationEnd u f.act)) :=
    r.quiet.trans (.emit _ _ _ (scopeKinds _ _ (.inl (r.stack.head.origin.trans r.origin.symm))))
  have roots := (q.store ((first.store r.turn.state.roots).1.drop f.act)).1
  obtain ⟨answer, reads, _, run⟩ := returned.decision
  let v := guardCut w st.id a reads
  have valid : Roots v.store := (guardCut_roots st.id a reads roots).1
  have strands : v.strands = m.strands := by
    unfold v guardCut
    rw [Machine.emit_strands]
    exact q.strands.trans first.strands
  have keys : v.members = m.members := by
    suffices v.members = w.members from this.trans (q.members.trans first.members)
    unfold v guardCut Machine.emit
    split <;> rfl
  have counts : ∀ x, v.counts x = m.counts x := by
    intro x
    suffices v.counts x = w.counts x from this.trans ((q.count x).trans (first.count x))
    unfold v guardCut Machine.emit
    split <;> rfl
  have acts : v.store.acts = (m.store.dropActivation f.act).acts := by
    unfold v
    rw [(guardCut_roots st.id a reads roots).2, (q.store ((first.store r.turn.state.roots).1.drop f.act)).2]
    change ((u.emit st.id (activationEnd u f.act)).store.dropActivation f.act).acts = _
    simp only [Store.dropActivation, (first.store r.turn.state.roots).2]
  simp only [settleGuard] at run
  split at run
  · simp only [Yields] at run
    refine r.publish prior returned.context ws owners ?_ ?_ ?_ ?_ ?_ a.header.readOnly run
    · rw [Machine.emit_strands]
      exact strands
    · change (v.emit st.id (a.header.effects a.target)).members = _
      unfold Machine.emit
      split <;> exact keys
    · intro x
      change (v.emit st.id (a.header.effects a.target)).counts x = _
      unfold Machine.emit
      split <;> exact counts x
    · rw [Machine.emit_store]
      exact valid
    · rw [Machine.emit_store]
      exact acts
  · split at run
    · rename_i ready
      simp only [Yields] at run
      exact r.installRetry prior returned.context issuer saved returned.acts owners
        strands keys counts valid acts ready run
    · cases run

theorem resume_cases {order : List StrandId} {ds : List Place} {w : Machine P}
    (run : Yields n (resumeCaller order eff w st ds)) :
    n = commit (w.setStrand st) eff ∨
    ∃ a, st.attempt = some a ∧ st.member = false ∧
      st.frames.map Frame.act = a.frames.map Frame.act ∧
      st.frames.map Frame.origin = a.frames.map Frame.origin ∧
      ds.any (fun d => d.root == a.result) = true ∧
      ∃ answer reads, evalTest st.holding (a.header.test []) w.store [] = .ok (answer, reads) ∧
        Yields n (settleGuard order eff (guardCut w st.id a reads) st a answer) := by
  unfold resumeCaller at run
  split at run
  · rename_i a active
    split at run
    · rename_i test
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at test
      split at run <;> try contradiction
      unfold finishGuard at run
      split at run
      · cases run
      · rename_i answer reads evaluated
        exact .inr ⟨a, active, test.1.1, test.1.2.1, test.1.2.2, test.2, answer, reads, evaluated, run⟩
    · exact .inl run
  · exact .inl run

theorem Executing.retCases (b : Option WindowBoundary) {results : List Owned}
    (r : Executing c env last m n u st f fs (.ret results)) (openEnd : last.ended = none)
    (run : Yields n (applyControl env u (windowStrand (running st) fs (.ret results) b) f fs (.ret results) accs eff)) :
    Advance c env last m n st.id ∨
      ∃ g gs w a, fs = g :: gs ∧
        GuardReturn env n u st f fs results eff (windowStrand (running st) fs (.ret results) b).windows w a ∧
        Quiet Any st.origin [] (popped u st.id f.act) w := by
  simp only [applyControl] at run
  cases fs with
  | nil =>
    left
    repeat' (split at run <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases run; done)
      | exact False.elim (endedImpossible (r.turn.notEnded openEnd) run)
      | exact r.discardResult (by assumption) (by assumption) run
      | exact r.lastRet (firstOwned results) run
      | exact r.lastRet (firstOwnedIf _ results) run
      | exact r.lastRet (res := none) (fun _ h => by cases h) run
  | cons g gs =>
    -- With a caller, the results go to the caller's destinations and the
    -- execution does not end.
    simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at run
    generalize hw : writePairs _ _ _ _ = wr at run
    cases wr with
    | error =>
      dsimp only at run
      repeat' split at run
      all_goals cases run
    | ok w =>
      dsimp only at run
      let ws := (windowStrand (running st) (g :: gs) (.ret results) b).windows
      have resume : Yields n (resumeCaller env.inputs.sharedOrder eff w
          { resumeWith st (g :: gs) with windows := ws } f.dests) := by
        repeat' split at run
        all_goals first
          | (cases run; done)
          | exact run
      change writePairs (popped u st.id f.act) st.id st.writes
        (if !f.dests.isEmpty then (f.dests.map st.reached).zip (results.map Held.owned)
         else []) = .ok w at hw
      have quiet : Quiet Any st.origin [] (popped u st.id f.act) w := by
        split at hw
        · refine Quiet.writes (st := st) ?_ (ownedPairs f.dests results) hw
          intro p hp
          rw [r.origin]
          exact (r.stack.head.dest p hp).redirect r.safe
        · rw [writePairs] at hw
          cases hw
          exact .refl _
      rcases resume_cases resume with eq | ⟨a, active, ctx, acts, origins, dest, decision⟩
      · exact .inl (r.pop (eff := eff) (w := w) ws (r.windowOwners b) quiet eq)
      · exact .inr ⟨g, gs, w, a, rfl, ⟨active, ctx, acts, origins, dest, hw, decision⟩, quiet⟩

theorem Executing.retNoAttempt (b : Option WindowBoundary) {results : List Owned}
    (r : Executing c env last m n u st f fs (.ret results)) (openEnd : last.ended = none)
    (ordinary : st.attempt = none ∨ st.member = true)
    (run : Yields n (applyControl env u (windowStrand (running st) fs (.ret results) b) f fs (.ret results) accs eff)) :
    Advance c env last m n st.id := by
  rcases r.retCases b openEnd run with done | ⟨_, _, _, _, _, returned, _⟩
  · exact done
  rcases ordinary with no | member
  · exact False.elim (by have eq := no.symm.trans returned.active; cases eq)
  · exact False.elim (Bool.false_ne_true (returned.context.symm.trans member))

end Kernel.Lineage
