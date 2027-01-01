module

public import Whitefoot.OwnProofs.CaptureRun
public import Whitefoot.OwnProofs.WholeRuns

/-! # From a frame's selected paths to the assignment of its activation -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {m n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {fn j : Nat} {b : Body Ty} {a : AState Ty} {G : TargetMap}
  {tracks : Holder Ty → Loc Ty → Prop} {old v : Valuation} {reads : List (Nat × Nat)}

omit [PointReading P] [DecidableEq Ty] in
private theorem same_frame {c : C} {env : Env} {t : StrandId} {y : Strand P} {g : Frame P}
    (reach : Reaches c env (Machine.start c) n)
    (left : n.strand? s = some st) (right : n.strand? t = some y)
    (hf : f ∈ st.frames) (hg : g ∈ y.frames) (eq : f.act = g.act) : st = y ∧ f = g := by
  have origins := (StrandOrigins.homes reach _ _ left f hf).symm.trans
    ((congrArg Prod.fst eq).trans (StrandOrigins.homes reach _ _ right g hg))
  obtain rfl := StrandOrigins.originsApart reach left right hf hg origins
  have same := Option.some.inj (left.symm.trans right)
  subst y
  have nd : (st.frames.map Frame.act).Nodup :=
    (List.nodup_append.mp (StrandOrigins.everyone reach _ _ left).nodup).1
  have flat : ∀ fs : List (Frame P), fs.flatMap (fun h => [h.act]) = fs.map Frame.act := by
    intro fs
    induction fs with
    | nil => rfl
    | cons h fs ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
  rw [← flat] at nd
  exact ⟨rfl, flatMap_member_unique nd hf hg (x := f.act) List.mem_cons_self (List.mem_singleton.mpr eq)⟩

/-- Recover the chosen paths for the actual source frame, with the
stack type function used by the row and return proofs. -/
theorem Account.at_frame (account : Account R.toRealized m f.act tracks reads v)
    (free : R.toRealized.MemberFree) (reach : Reaches R.code R.env (Machine.start R.code) m)
    (found : m.strand? s = some st) (mem : f ∈ st.frames)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (state : R.stateAt fn j = some a) :
    ∃ G, Paths tracks R.tc v m.store (R.rootTy st.frames m.store) f.act G b a := by
  have plain := free.stack reach found
  have paths := account.paths s st f found (by rwa [speakers_plain plain]) (plain f mem)
    fn j b a (Realized.MemberFree.stateNode_of point) body (Realized.ins_of_stateAt body state)
  rw [readFrames_plain _ plain] at paths
  exact paths

/-- No other speaker can demand a different assignment for this
activation. Uniqueness follows from the execution alone, without
agreement or capture transport at the destination. -/
theorem Paths.account (paths : Paths tracks R.tc v n.store (R.rootTy st.frames n.store) f.act G b a)
    (free : R.toRealized.MemberFree) (reach : Reaches R.code R.env (Machine.start R.code) n)
    (found : n.strand? s = some st) (mem : f ∈ st.frames)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (state : R.stateAt fn j = some a)
    (operands : ∀ i z, (i, z) ∈ reads → v (.at i) = z)
    (update : Update b j old v) :
    Account R.toRealized n f.act tracks reads v ∧ Advances R.toRealized m n f.act old v := by
  have unique (t) (y : Strand P) (g : Frame P) (look : n.strand? t = some y)
      (member : g ∈ speakers y.frames) (same : g.readAct = f.act) : st = y ∧ f = g := by
    have plain := free.stack reach look
    rw [speakers_plain plain] at member
    exact same_frame reach found look mem member (same.symm.trans (plain g member))
  have atPoint := Realized.MemberFree.stateNode_of point
  constructor
  · refine ⟨operands, ?_⟩
    intro t y g look member same i k c dest pos prog settled
    obtain ⟨rfl, rfl⟩ := unique t y g look member same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans atPoint))
    have sameBody := Option.some.inj (prog.symm.trans body)
    subst c
    have sameState := Option.some.inj (state.symm.trans (Realized.stateAt_of (R := R) body settled))
    subst dest
    rw [readFrames_plain _ (free.stack reach found)]
    exact ⟨G, paths⟩
  · intro _ _ _ _ _ _ t y g look member same i k c pos prog
    obtain ⟨rfl, rfl⟩ := unique t y g look member same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans atPoint))
    have sameBody := Option.some.inj (prog.symm.trans body)
    subst c
    exact update

/-- A caller in the returning stack either stays suspended with all
values unchanged or takes fresh readings at its resumption point. -/
theorem Account.after_return {m1 : Machine P} {g h : Frame P} {rest : List (Frame P)}
    {store : Store} {evs : List RowEvent} {r : List Owned} {e : List Effect}
    {dest : Strand P} {priorReads : List (Nat × Nat)}
    (account : Account R.toRealized m h.act tracks priorReads (R.val m h))
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (prior : R.AgreedRun m)
    (run : R.Running m s st f) (stack : st.frames = f :: g :: rest)
    (res : R.result m st f = .ok store evs (.ret r))
    (step : applyControl R.env (m.afterRow s store evs)
      { st with steps := st.steps + 1, frames := f :: g :: rest } f (g :: rest) (.ret r)
      (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m1 e)
    (after : Reaches R.code R.env (Machine.start R.code) (commit m1 e))
    (found : (commit m1 e).strand? s = some dest) (remaining : dest.frames = g :: rest)
    (mem : h ∈ g :: rest) (point : R.nodeOf h.point = some (fn, j))
    (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a)
    (shape : CaptureFresh.sourceShape b = true)
    (fresh : ∀ i z, (i, z) ∈ reads → CaptureFresh.freshAt b j i = true)
    (same : ∀ i z w, (i, z) ∈ reads → (i, w) ∈ reads → z = w)
    (silent : h.act ∈ waitingActs (commit m1 e) → reads = []) :
    ∃ next, Account R.toRealized (commit m1 e) h.act tracks reads next ∧
      Advances R.toRealized m (commit m1 e) h.act (R.val m h) next ∧
      (h.act ∈ waitingActs m → h.act ∈ waitingActs (commit m1 e) → next = R.val m h) ∧
      Resumes R.toRealized (commit m1 e) h.act (R.val m h) next ∧
      CaptureFresh.Draws reads (R.val m h) next := by
  obtain ⟨G, paths⟩ := account.at_frame (R := R) free before run.2.2.1
    (by rw [stack]; exact List.mem_cons_of_mem _ mem) point body state
  have returned := Paths.return_step reach prior run stack res step mem point body state paths
  rw [← remaining] at returned mem
  by_cases waits : h.act ∈ waitingActs (commit m1 e)
  · have no := silent waits
    have both := Paths.account (R := R) (m := m) (reads := reads) (old := R.val m h)
      returned free after found mem point body state (by simp [no]) (.inl rfl)
    exact ⟨_, both.1, both.2, fun _ _ => rfl, .inl rfl, .same _ _⟩
  · obtain ⟨frame, operands, renewed⟩ := returned.resume (Realized.ins_of_stateAt body state) shape fresh same
    have both := Paths.account (R := R) (m := m) renewed free after found mem point body state operands frame.update
    exact ⟨_, both.1, both.2, fun _ w => (waits w).elim, .inr ⟨s, dest, h, fn, j, b, reads, found, mem, rfl,
      point, body, shape, CaptureFresh.compatible_of_reads fresh same, rfl⟩, CaptureFresh.renew_draws _ _ _ _⟩


omit [DecidableEq Ty] in
/-- The running frame cannot also occur lower on any stack or as
the head of a strand waiting for a host outcome. -/
theorem running_active {rest : List (Frame P)}
    (free : R.toRealized.MemberFree) (reach : Reaches R.code R.env (Machine.start R.code) m)
    (look : m.strand? s = some st) (running : st.mode = .run) (stack : st.frames = f :: rest) :
    f.act ∉ waitingActs m := by
  intro waits
  have top : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
  obtain ⟨y, mem, atY⟩ := List.mem_flatMap.mp waits
  have found := strand?_of_nodup (distinct_of_reaches reach).strands mem
  have plain := free.stack reach found
  rw [speakers_plain plain] at atY
  have one (g : Frame P) (hg : g ∈ y.frames) (same : g.readAct = f.act) : st = y :=
    (same_frame reach look found top hg (same.symm.trans (plain g hg))).1
  rcases List.mem_append.mp atY with below | host
  · obtain ⟨g, hg, same⟩ := List.mem_map.mp below
    have eq := one g (List.mem_of_mem_drop hg) same
    subst y
    have nd : (st.frames.map Frame.act).Nodup :=
      (List.nodup_append.mp (StrandOrigins.everyone reach _ _ look).nodup).1
    have act := (plain g (List.mem_of_mem_drop hg)).symm.trans same
    rw [stack, List.map_cons, List.nodup_cons] at nd
    rw [stack, List.drop_succ_cons, List.drop_zero] at hg
    exact nd.1 (List.mem_map.mpr ⟨g, hg, act⟩)
  · cases mode : y.mode <;> simp only [mode, List.not_mem_nil] at host
    all_goals try contradiction
    obtain ⟨g, hg, same⟩ := List.mem_map.mp host
    have head : y.frames.head? = some g := by simpa using hg
    have eq := one g (List.mem_of_mem_head? (Option.mem_def.mpr head)) same
    subst y
    rw [running] at mode
    contradiction

section Idle

variable {act : ActId} {src : StepSource} {t : StrandId}

omit [DecidableEq Ty] in
/-- A caller below the top frame is not moved. -/
theorem Idle.below {rest : List (Frame P)} {g : Frame P}
    (reach : Reaches R.code R.env (Machine.start R.code) m) (look : m.strand? t = some st)
    (stack : st.frames = f :: rest) (mem : g ∈ rest) : Idle m n src g.act := by
  intro s y h tail _ found top same _ _ _ _ _
  have inside : g ∈ st.frames := by rw [stack]; exact List.mem_cons_of_mem _ mem
  have eq := (same_frame reach found look (by rw [top]; exact List.mem_cons_self) inside same).1
  subst eq
  have nd : (y.frames.map Frame.act).Nodup :=
    (List.nodup_append.mp (StrandOrigins.everyone reach _ _ found).nodup).1
  rw [top] at stack nd
  obtain ⟨rfl, rfl⟩ := List.cons.inj stack
  rw [List.map_cons, List.nodup_cons] at nd
  exact (nd.1 (same ▸ List.mem_map_of_mem mem)).elim

/-- A strand that took no turn moved no frame. -/
theorem Idle.other {c : C} {env : Env} {g : Frame P} (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? t = some st) (mem : g ∈ st.frames) (ne : ∀ s, src = .strand s → s ≠ t) :
    Idle m n src g.act := by
  intro s y h tail turn found top same _ _ _ _ _
  have eq := (same_frame reach found look (by rw [top]; exact List.mem_cons_self) mem same).1
  subst eq
  exact (ne s turn ((ExitOthers.strand_id found).symm.trans (ExitOthers.strand_id look))).elim

omit [DecidableEq Ty] in
/-- The activations of a halted stack stand where they stood. -/
theorem Idle.halted {g : Frame P} (free : R.toRealized.MemberFree)
    (after : Reaches R.code R.env (Machine.start R.code) n) (look : n.strand? t = some st)
    (stands : Halted st) (mem : g ∈ st.frames) : Idle m n src g.act := by
  intro s _ _ _ _ _ _ _ _ _ y found ⟨h, here, same⟩
  have plain := free.stack after found
  rw [speakers_plain plain] at here
  rw [(same_frame after found look here mem ((plain h here).symm.trans same)).1]
  exact stands

end Idle

/-- The two stack changes that take the caller directly from the
row-end store or add a fresh frame and its arguments there. -/
inductive Continued (d : RowDone C P Ty) (n : Machine P) (dest : Strand P)
    (p : P) (rest : List (Frame P)) : Prop where
  | moved (frames : dest.frames = { d.f with point := p } :: rest) (store : n.store = d.store)
  | called {callee : Frame P} {entry : P} {args : List (String × Held)} {ds : List Place}
      (call : d.ctl = .call entry args ds p)
      (frames : dest.frames = callee :: { d.f with point := p } :: rest)
      (act : callee.act = (d.f.origin, (d.m.counts d.f.origin).acts))
      (store : n.store = bindArgs d.store callee.act args)

omit [PointReading P] in
/-- A continuation changes the top point and may push a callee.
Transfer each older selection through that same change of stack. -/
theorem Continued.transfer {d : RowDone C P Ty} {dest : Strand P} {p : P}
    {rest : List (Frame P)} {g : Frame P} {k : Nat} (move : Continued d n dest p rest)
    (step : d.R.Goes d.m (.strand d.strand) n) (stack : d.st.frames = d.f :: rest)
    (found : n.strand? d.strand = some dest) (point : d.R.nodeOf p = some (d.fn, k))
    (mem : g ∈ d.st.frames)
    (paths : Paths tracks d.R.tc v d.store (d.R.rootTy d.st.frames d.store) g.act G b a) :
    Paths tracks d.R.tc v n.store (d.R.rootTy dest.frames n.store) g.act G b a := by
  cases move with
  | moved frames store =>
    rw [frames, store]
    unfold SeqRun.rootTy
    rw [stackRootTy_point d.point point, ← stack]
    exact paths
  | called _ frames act store =>
    exact Paths.pushed d stack step (List.mem_of_find?_eq_some found) frames act store point mem paths

/-- Every older caller keeps the complete function. Its waiting site
and the permissions of intervening calls come from source agreement. -/
theorem Account.suspended (d : RowDone C P Ty) {rest : List (Frame P)}
    {dest : Strand P} {p : P} {g : Frame P}
    (account : Account d.R.toRealized d.m g.act tracks reads (d.R.val d.m g))
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (stack : d.st.frames = d.f :: rest) (found : n.strand? d.strand = some dest)
    (move : Continued d n dest p rest) (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node p)
    (mem : g ∈ rest) :
    Account d.R.toRealized n g.act tracks [] (d.R.val d.m g) ∧
      Advances d.R.toRealized d.m n g.act (d.R.val d.m g) (d.R.val d.m g) := by
  obtain ⟨_, _, _, _, _, _, site⟩ := waiting_at d stack mem
  have was : g ∈ d.st.frames := by rw [stack]; exact List.mem_cons_of_mem _ mem
  obtain ⟨G, paths⟩ := account.at_frame (R := d.R) free before d.running.2.2.1 was
    site.waits.point site.waits.body site.waits.state
  have out := Paths.through_row d stack mem site.waits.point site.waits.body site.waits.state paths
  obtain ⟨k, point, _⟩ := goes
  have landed := move.transfer step stack found point was out
  have member : g ∈ dest.frames := by
    cases move with
    | moved frames _ => rw [frames]; exact List.mem_cons_of_mem _ mem
    | called _ frames _ _ => rw [frames]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
  exact Paths.account (R := d.R) landed free after found member site.waits.point site.waits.body
    site.waits.state (by simp) (.inl rfl)

/-- Supply the actual incoming choices to the row, then transfer the
very same converted paths to the continuation's stack. In the call
case the caller is already at its resume point when waiting starts. -/
theorem Account.continue_row (d : RowDone C P Ty) {rest : List (Frame P)}
    {dest : Strand P} {p : P} {previous : List (Nat × Nat)}
    (account : Account d.R.toRealized d.m d.f.act tracks previous (d.R.val d.m d.f))
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (stack : d.st.frames = d.f :: rest) (found : n.strand? d.strand = some dest)
    (move : Continued d n dest p rest) (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node p)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ i z, (i, z) ∈ reads → CaptureFresh.freshAt d.b k i = true)
    (same : ∀ i z w, (i, z) ∈ reads → (i, w) ∈ reads → z = w) :
    ∃ k G next, d.R.nodeOf p = some (d.fn, k) ∧
      Account d.R.toRealized n d.f.act (Arrived d k G tracks next) reads next ∧
      Advances d.R.toRealized d.m n d.f.act (d.R.val d.m d.f) next ∧
      (d.f.act ∈ waitingActs d.m → d.f.act ∈ waitingActs n → next = d.R.val d.m d.f) ∧
      CaptureFresh.Renews d.b k reads (d.R.val d.m d.f) next := by
  have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
  obtain ⟨G, paths⟩ := account.at_frame (R := d.R) free before d.running.2.2.1 top d.point d.body d.state
  obtain ⟨k, a, point, edge, state, _⟩ := HostSites.onward d goes
  obtain ⟨next, frame, _, _, operands, renews, out⟩ :=
    selected_row_values d edge state shape (fresh k point) same (paths.choices fun _ => rfl)
  let caller := { d.f with point := p }
  have landed := move.transfer (g := d.f) step stack found point top out
  have member : caller ∈ dest.frames := by
    cases move with
    | moved frames _ => rw [frames]; exact List.mem_cons_self
    | called _ frames _ _ => rw [frames]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have both := Paths.account (R := d.R) (m := d.m) (f := caller) landed free after found
    member point d.body state operands frame.update
  have active := running_active (R := d.R) free before d.running.2.2.1 d.running.2.2.2.2.1 stack
  exact ⟨k, G, next, point, both.1, both.2, fun wait => (active wait).elim, renews⟩

/-- A new callee has no predecessor frame of its activation. Its
ordinary reads are installed once, using the actual argument bindings. -/
theorem callee_account (d : RowDone C P Ty) {entry resume : P} {args : List (String × Held)}
    {ds : List Place} {rest : List (Frame P)} {dest : Strand P} {callee : Frame P}
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (ctl : d.ctl = .call entry args ds resume)
    (stack : d.st.frames = d.f :: rest) (step : d.R.Goes d.m (.strand d.strand) n)
    (found : n.strand? d.strand = some dest)
    (frames : dest.frames = callee :: { d.f with point := resume } :: rest)
    (act : callee.act = (d.f.origin, (d.m.counts d.f.origin).acts))
    (start : callee.point = entry) (mode : dest.mode = .run)
    (stored : n.store = bindArgs d.store callee.act args)
    (starts : ∀ i c, d.R.nodeOf entry = some (i, 0) → d.R.prog[i]? = some c → 0 < c.nodes.length)
    (same : ∀ i z w, (i, z) ∈ reads → (i, w) ∈ reads → z = w) (arguments : PlainArguments n.store)
    (prior : Valuation) :
    ∃ i c next, d.R.nodeOf entry = some (i, 0) ∧ d.R.prog[i]? = some c ∧
      Account d.R.toRealized n callee.act (FromArgument c n.store callee.act) reads next ∧
      Advances d.R.toRealized d.m n callee.act prior next ∧
      (callee.act ∈ waitingActs d.m → callee.act ∈ waitingActs n → next = prior) ∧
      CaptureFresh.Draws reads prior next := by
  let next := CaptureFresh.renew 0 (fun _ => (none : Option (Loc Ty))) reads prior
  obtain ⟨i, c, a, point, body, state, paths⟩ :=
    call_paths d ctl stack step (List.mem_of_find?_eq_some found) frames act stored starts arguments next
  have comp : CaptureFresh.compatible c 0 reads = true :=
    CaptureFresh.compatible_of_reads (fun _ _ _ => rfl) same
  have operands : ∀ x z, (x, z) ∈ reads → next (.at x) = z :=
    fun _ _ hit => CaptureFresh.formed comp (fun _ => none) prior hit
  have mem : callee ∈ dest.frames := by rw [frames]; exact List.mem_cons_self
  have atEntry : d.R.nodeOf callee.point = some (i, 0) := by rw [start]; exact point
  have account := (Paths.account (R := d.R) (m := d.m) (old := next) paths free after found mem
    atEntry body state operands (.inl rfl)).1
  have absent (y : Strand P) (hy : y ∈ d.m.strands) (g : Frame P) (hg : g ∈ y.frames) :
      g.readAct ≠ callee.act := by
    rw [free.acts _ before y hy g hg, act]
    exact Hold.act_ne_called d.reached hy hg _
  refine ⟨i, c, next, point, body, account, ?_, ?_, CaptureFresh.renew_draws 0 _ reads prior⟩
  · intro t y g look member eq
    rw [speakers_plain (free.stack before look)] at member
    exact (absent y (List.mem_of_find?_eq_some look) g member eq).elim
  · intro _ waits
    exact (running_active (R := d.R) free after found mode frames waits).elim

end Kernel.CaptureArrival
