module

public import Whitefoot.OwnProofs.EntryKeySets

/-!
# The places calls save cover no key set of a waiting frame

A call saves the place its result goes to, and the frames below the callee wait
until it returns. No such place covers a key set that a valid reference of a
waiting frame depends on (`Clear`), at every machine of an agreed run
(`savedClear`). `EntryKeys.keysHeld` says this of the references a frame was
passed as arguments, from the premise `RowSelectionKept`. This module says it of
every valid reference, without a premise.

* When a call saves the place, the key set is live, as every key set of a
  waiting frame that agrees is (`waiting_live`). So it is release work. The
  place holds none: it is a binding the call empties, or it is ready for the
  result (`dest_quiet`).
* While the frame waits, the references it holds are among those it held
  before (`RefsFrom`), and the places saved above it stay the same.
-/

@[expose] public section


namespace Kernel
namespace SavedKeys

open ExitFacts BinderSet Strands ControlSame Hold StrandLocal OpenStates

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The references an activation holds -/

/-- Each reference a binding of `a` holds in `t` was the one it held in `s`. -/
def RefsFrom (s t : Store) (a : ActId) : Prop :=
  ∀ x w ts, t.root? (.binding a x) = some w → w.targets = some ts → s.root? (.binding a x) = some w

theorem RefsFrom.trans {s t u : Store} {a : ActId} (h : RefsFrom s t a) (h' : RefsFrom t u a) : RefsFrom s u a :=
  fun x w ts hr ht => h x w ts (h' x w ts hr ht) ht

theorem RefsFrom.plain {s t : Store} (steps : StackOrder.Plain s t) (a : ActId) : RefsFrom s t a :=
  fun _ _ _ hr ht => CallScope.plain_reference steps hr ht

theorem RefsFrom.bind {s : Store} {a fresh : ActId} (ne : a ≠ fresh) (args : List (String × Held)) :
    RefsFrom s (bindArgs s fresh args) a := by
  intro x w ts hr _
  rwa [(FrameStep.bindArgs_roots s fresh args).2 _ (fun _ he => ne (Root.binding.inj he).1)] at hr

/-- A row installs no reference in a binding of another activation. -/
theorem RefsFrom.row {s : StrandId} {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent}
    {ctl : Control P} (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok t evs ctl) {a : ActId} (ne : a ≠ f.act) : RefsFrom m.store t a := by
  intro x w ts hr ht
  rcases CallScope.row_reference reach run res hr ht with prior | ⟨⟨_, eq⟩, _⟩
  · exact prior
  · exact (ne (Root.binding.inj eq).1).elim

/-! ## The key sets of a stack -/

/-- A valid reference of frame `g`'s state depends on key set `q`. -/
def RefKey (R : SeqRun C P Ty) (s : Store) (g : Frame P) (q : Place) : Prop :=
  ∃ fn j b a z e, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    z ∈ a.holders ∧ z.invalid = none ∧ s.root? (.binding g.act z.name) = some e ∧ q ∈ e.selectors

/-- No place a frame of the stack writes on its return covers a key set of a
frame below it. -/
def Clear (R : SeqRun C P Ty) (s : Store) (gs : List (Frame P)) : Prop :=
  gs.Pairwise fun above g => ∀ q, RefKey R s g q → ∀ d ∈ above.dests, d.covers q = false

theorem selectors_targets {e : Held} {q : Place} (h : q ∈ e.selectors) : ∃ ts, e.targets = some ts := by
  cases e with
  | owned => simp [Held.selectors] at h
  | ref | range => exact ⟨_, rfl⟩

omit [Code C P] in
theorem RefKey.back {s t : Store} {g : Frame P} {q : Place} (came : RefsFrom s t g.act) (h : RefKey R t g q) :
    RefKey R s g q := by
  obtain ⟨fn, j, b, a, z, e, point, body, state, hz, valid, saved, he⟩ := h
  obtain ⟨ts, ht⟩ := selectors_targets he
  exact ⟨fn, j, b, a, z, e, point, body, state, hz, valid, came _ e ts saved ht, he⟩

variable {s t : Store} {f f' : Frame P} {gs : List (Frame P)}

omit [Code C P] in
/-- Only the frames below the top hold references `Clear` speaks of. -/
theorem Clear.keep (h : Clear R s gs) (came : ∀ g ∈ gs.tail, RefsFrom s t g.act) : Clear R t gs := by
  cases gs with
  | nil => exact List.Pairwise.nil
  | cons f gs =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun g hg q key => first g hg q (key.back (came g hg)),
      rest.imp_of_mem fun _ hg old q key => old q (key.back (came _ hg))⟩

omit [Code C P] in
/-- The top frame moves and saves the same places. -/
theorem Clear.head (h : Clear R s (f :: gs)) (dests : f'.dests = f.dests) : Clear R s (f' :: gs) := by
  obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
  exact List.pairwise_cons.mpr ⟨fun g hg q key d hd => first g hg q key d (by rw [← dests]; exact hd), rest⟩

omit [Code C P] in
/-- The key sets of the frames that wait and agree are live. -/
theorem waiting_live {frames : List (Frame P)} : ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P),
    R.SuspendedAgree m frames holes above rest → ∀ g ∈ rest, ∀ q, RefKey R m.store g q →
      EntryKeys.Backed m.store q
  | [], _, _, _ => fun g hg => by cases hg
  | h :: rest, holes, above, agree => by
    simp only [SeqRun.SuspendedAgree] at agree
    obtain ⟨⟨fn, j, b, a, point, body, state, held⟩, _, _, below⟩ := agree
    intro g hg q key
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨fn', j', b', a', z, e, point', body', state', hz, valid, saved, he⟩ := key
      rw [point] at point'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
      rw [body] at body'
      obtain rfl := Option.some.inj body'
      rw [state] at state'
      obtain rfl := Option.some.inj state'
      obtain ⟨w, _, root, _, _, _, _, fits⟩ := holder_of_frameAgrees held hz valid
      rw [saved] at root
      obtain rfl := Option.some.inj root
      unfold heldFits at fits
      split at fits
      · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp fits).2 q he
      · cases fits
    · exact waiting_live rest _ h below g hg q key

/-! ## The control of a row -/

section Controls

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- A place a row's control saves for a call's result, or writes itself, is a
binding of the running activation or covers no live key set. -/
theorem dest_quiet (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl) {dest : Place}
    (hd : dest ∈ ctl.pendingDest) :
    (∃ y, dest = Place.binding f.act y) ∨ ∀ q, EntryKeys.Backed u q → dest.covers q = false := by
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  obtain ⟨⟨fn', j', b', a, point, body, state, agree⟩, _⟩ := running_agrees run running stack
  rw [rf.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [rf.body] at body
  obtain rfl := Option.some.inj body
  have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
      atNode := rf.hn, state
      out := SeqRun.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
      agrees := agree, shared := SeqRun.shares_of_running run.share running rf.point rf.body state
      history := run }
  exact EntryKeys.dest_quiet d hd

/-- No control installs a reference in a binding of a frame there was. -/
theorem control_refs (reach : R.Reached m) (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (vals : HostCalls.supplied env M1 f.origin ctl)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers ctl
      accs eff = .next m₂ e) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames) :
    RefsFrom u m₂.store g.act := by
  have equal : m₂.store = M1.store → RefsFrom u m₂.store g.act := by
    intro eq x w ts saved _
    rw [eq, S.hM1] at saved
    exact saved
  have plain : StackOrder.Plain M1.store m₂.store → RefsFrom u m₂.store g.act := by
    intro steps
    rw [← S.hM1]
    exact RefsFrom.plain steps _
  cases ctl with
  | goto n => exact equal (goto_store hss)
  | scopeExit es rs n => exact equal (scopeExit_store hss)
  | join n => exact equal (join_store hss)
  | joinOne dest n => exact equal (joinOne_store hss)
  | atomicBegin o hd n => exact equal (atomicBegin_store hss)
  | atomicEnd n => exact equal (atomicEnd_store hss)
  | call entry args dests resume =>
    rw [call_store hss, S.hM1]
    exact RefsFrom.bind (by rw [S.hM1c]; exact act_ne_called reach hy hg _) args
  | tail entry args rel =>
    rw [tail_store hss, S.hM1]
    exact RefsFrom.bind (by rw [S.hM1c]; exact act_ne_called reach hy hg _) args
  | start entry args dest n walk =>
    rw [start_store hss, S.hM1]
    exact RefsFrom.bind (by rw [S.hM1c]; exact act_ne_started reach hy hg _) args
  | ret r => exact plain (StackOrder.ret_store .refl hss)
  | share o dest n => exact plain (StatementBindings.share_plain hss)
  | close handle dest n => exact plain (close_ctl_plain hss)
  | create kind w v dest n => exact plain (StatementBindings.create_plain hss)
  | input dest n => exact plain (StackOrder.Plain.input .refl vals hss)
  | host name args waits dest writes n => exact plain (StackOrder.Plain.host .refl vals hss)
  | endExecution name args status dest => exact equal (StackOrder.end_store hss)
  | _ => exact False.elim S.rf.edge

omit [Code C P] in
/-- Replacing a strand, and perhaps adding one. -/
theorem set_clear {st' : Strand P} {extra : List (Strand P)} (hs : m₂.strands = setL (m.strands ++ extra) st')
    (id : st'.id = st.id) (others : ∀ y ∈ m.strands, y.id ≠ st.id → Clear R m₂.store y.frames)
    (added : ∀ y ∈ extra, Clear R m₂.store y.frames) (own : Clear R m₂.store st'.frames) :
    ∀ y ∈ m₂.strands, Clear R m₂.store y.frames := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', ne⟩
  · exact own
  · rcases List.mem_append.mp hy' with h | h
    · exact others y h (by rw [← id]; exact ne)
    · exact added y h

omit [Code C P] in
theorem set_clear_one {st' : Strand P} (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → Clear R m₂.store y.frames)
    (own : Clear R m₂.store st'.frames) : ∀ y ∈ m₂.strands, Clear R m₂.store y.frames :=
  set_clear (extra := []) (by rw [List.append_nil]; exact hs) id others (fun _ h => by cases h) own

/-- A row and its control keep the saved places clear. -/
theorem control_clear (reach : R.Reached m) (run : R.AgreedRun m) (reach' : R.Reached (commit m₂ e))
    (agree : R.AllAgree (commit m₂ e)) (ended : m₂.ended = none) (old : ∀ y ∈ m.strands, Clear R m.store y.frames)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u evs ctl) (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (vals : HostCalls.supplied env M1 f.origin ctl)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers ctl
      accs eff = .next m₂ e) : ∀ y ∈ m₂.strands, Clear R m₂.store y.frames := by
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have back : ∀ y ∈ m.strands, ∀ g ∈ y.frames, g.act ≠ f.act → RefsFrom m.store m₂.store g.act :=
    fun y hy g hg ne => (RefsFrom.row reach running res ne).trans (control_refs reach S vals hss hy hg)
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → Clear R m₂.store y.frames := fun y hy ne =>
    (old y hy).keep fun g hg => back y hy g (List.mem_of_mem_tail hg) fun same => ne
      ((ExitHistory.frame_ids reach running.2.1 hy g (List.mem_of_mem_tail hg)).symm.trans
        ((congrArg (fun a : ActId => R.order.home a.1) same).trans
          (ExitHistory.frame_ids reach running.2.1 S.hmem f top)))
  have low : Clear R m₂.store (f :: callers) := by
    have h := old st S.hmem
    rw [stack] at h
    refine h.keep fun g hg => ?_
    have hg : g ∈ callers := hg
    exact back st S.hmem g (by rw [stack]; exact List.mem_cons_of_mem _ hg) (lower_act reach S.hmem stack hg)
  cases ctl with
  | goto n =>
    have h2 := goto_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | scopeExit es rs n =>
    have h2 := scopeExit_out hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | create kind w v dest n =>
    have h2 := ctlCreate_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | share o dest n =>
    have h2 := ctlShare_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | close handle dest n =>
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | join n =>
    have h2 := join_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with children := [] }) rfl)
  | joinOne dest n =>
    obtain ⟨i, _, _, _, _, h2⟩ := joinOne_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others
      (low.head (f' := { f with children := f.children.filter (· != i) }) rfl)
  | atomicBegin o hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others low
  | atomicEnd n =>
    obtain ⟨_, _, h2⟩ := atomicEnd_out hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | start entry args dest n walk =>
    obtain ⟨started, h2, _, frames, _, _, _⟩ := start_out hss
    rw [S.hM1s] at h2
    refine set_clear (st := st) (extra := [started]) h2 rfl others (fun y hy => ?_)
      (low.head (f' := { f with point := n, children := f.children ++ [started.id] }) rfl)
    rw [List.mem_singleton.mp hy, frames]
    exact List.pairwise_singleton _ _
  | call entry args dests resume =>
    have h2 := call_strands hss
    rw [S.hM1s] at h2
    refine set_clear_one (st := st) h2 rfl others (List.pairwise_cons.mpr
      ⟨fun g hg q key dest hd => ?_, low.head (f' := { f with point := resume }) rfl⟩)
    have stands : (commit m₂ e).strand? st.id = some { st with
        steps := st.steps + 1
        frames := { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests, origin := f.origin } ::
          { f with point := resume } :: callers } := by
      show strandAt m₂.strands st.id = some _
      rw [h2]
      exact strandAt_setL_self (OtherRoots.strand_of reach S.hmem) rfl
    have mem' := List.mem_of_find?_eq_some stands
    have waits : R.SuspendedAgree (commit m₂ e)
        ({ point := entry, act := (f.origin, (M1.counts f.origin).acts), dests, origin := f.origin } ::
          { f with point := resume } :: callers) []
        { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests, origin := f.origin }
        ({ f with point := resume } :: callers) := by
      have both := agree.2 ended _ _ stands
      have idle : ({ st with
          steps := st.steps + 1
          frames := { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests, origin := f.origin } ::
            { f with point := resume } :: callers } : Strand P).awaited = [] := Strand.awaited_run running.2.2.2.2.1
      rw [idle] at both
      exact both.2
    have live : EntryKeys.Backed m₂.store q := waiting_live _ _ _ waits g hg q key
    have hd : dest ∈ dests := hd
    refine Bool.eq_false_iff.mpr fun cover => ?_
    rcases dest_quiet reach run running stack res (dest := dest) hd with ⟨y, rfl⟩ | quiet
    · obtain ⟨w, value, work⟩ := UpdateReturn.selector_work live cover
      simp only [SeqRun.SuspendedAgree] at waits
      obtain ⟨⟨_, _, _, _, _, _, _, held⟩, _⟩ := waits
      have none := UpdateReturn.hole_owned (x := y) held (List.mem_append_right [] hd) rfl value
      rw [work] at none
      cases none
    · have root : q.root = dest.root := (ov_covers_iff.mp cover).1
      have same : m₂.store.root? q.root = M1.store.root? q.root := call_same hss fun x => by
        intro eq
        exact Nat.lt_irrefl _
          ((StackOrder.destsBelow reach' mem' _ List.mem_cons_self dest hd).2 _ x (root.symm.trans eq))
      have before : EntryKeys.Backed M1.store q := live.same same.symm
      rw [S.hM1] at before
      rw [quiet q before] at cover
      cases cover
  | ret r =>
    rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨g, rest, eq, h2⟩
    · rw [S.hM1s] at h2
      intro y hy
      rw [h2] at hy
      by_cases same : y.id = st.id
      · obtain rfl := strand_eq_of_id reach hy S.hmem same
        rw [stack]
        exact low
      · exact others y hy same
    · rw [S.hM1s] at h2
      exact set_clear_one (st := st) h2 rfl others List.Pairwise.nil
    · rw [S.hM1s] at h2
      exact set_clear_one (st := st) h2 rfl others List.Pairwise.nil
    · rw [S.hM1s] at h2
      rw [eq] at low
      exact set_clear_one (st := st) h2 rfl others (List.pairwise_cons.mp low).2
  | input dest n =>
    have h2 := ctlInput_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | host name args waits dest writes n =>
    obtain ⟨mode, h2, _⟩ := ctlHost_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' := { f with point := n }) rfl)
  | endExecution name args status dest =>
    have h2 := ctlEnd_strands hss
    rw [S.hM1s] at h2
    intro y hy
    rw [h2] at hy
    by_cases same : y.id = st.id
    · obtain rfl := strand_eq_of_id reach hy S.hmem same
      rw [stack]
      exact low
    · exact others y hy same
  | tail entry args rel =>
    have h2 := tail_strands hss
    rw [S.hM1s] at h2
    exact set_clear_one (st := st) h2 rfl others (low.head (f' :=
      { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := f.dests, origin := f.origin }) rfl)
  | _ => exact False.elim S.rf.edge

end Controls

/-! ## The other steps of a strand -/

section Waits

variable {s : StrandId} {st : Strand P} {m₂ : Machine P} {e : List Effect}

omit [Code C P] in
/-- A step that installs no reference and moves at most the head of the
stepping strand. -/
theorem still_clear {st' : Strand P} (old : ∀ y ∈ m.strands, Clear R m.store y.frames) (mem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id) (plain : StackOrder.Plain m.store m₂.store)
    (head : Clear R m₂.store st.frames → Clear R m₂.store st'.frames) :
    ∀ y ∈ m₂.strands, Clear R m₂.store y.frames := by
  have all : ∀ y ∈ m.strands, Clear R m₂.store y.frames := fun y hy =>
    (old y hy).keep fun g _ => RefsFrom.plain plain g.act
  exact set_clear_one (st := st) hs id (fun y hy _ => all y hy) (head (all st mem))

/-- A step a strand owes installs no reference and leaves the frames. -/
theorem pending_clear (reach : R.Reached m) (old : ∀ y ∈ m.strands, Clear R m.store y.frames)
    (live : m.ended = none) {p : Pending} {rest : List Pending} (hs : m.strand? s = some st)
    (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e) :
    ∀ y ∈ m₂.strands, Clear R m₂.store y.frames := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have origin := pendingHeadOrigin C P Ty R m s st p rest reach live hs hp
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [release_strands hr] at h2
      exact still_clear (st := st) old mem h2 rfl (by
        rw [setStrand_store]
        exact StackOrder.Plain.release .refl hr) fun h => h
  | endOfLife o recv =>
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [endOfLife_strands hr] at h2
      exact still_clear (st := st) old mem h2 rfl (by
        rw [setStrand_store]
        exact StackOrder.life_plain reach hr) fun h => h
  | drop act =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      have h2 := setStrand_strands ((m.emit st.id (activationEnd m act)).dropActivation act)
        { st with steps := st.steps + 1, pending := rest,
                  completed := st.completed || (st.frames.isEmpty && rest.isEmpty) }
      rw [Machine.dropActivation_strands, Machine.emit_strands] at h2
      have after : ((((m.emit st.id (activationEnd m act)).dropActivation act).setStrand
          { st with steps := st.steps + 1, pending := rest,
                    completed := st.completed || (st.frames.isEmpty && rest.isEmpty) } : Machine P)).store =
          m.store.dropActivation act := by
        rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
      exact still_clear (st := st) old mem h2 rfl (by rw [after]; exact .drop .refl _) fun h => h

end Waits

/-! ## Every machine of an agreed run -/

/-- A step of a strand keeps the saved places clear. -/
theorem step_clear (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId} {m₂ : Machine P} {e : List Effect}
    (reach' : R.Reached (commit m₂ e)) (agree : R.AllAgree (commit m₂ e)) (ended : m₂.ended = none)
    (old : ∀ y ∈ m.strands, Clear R m.store y.frames) (hss : stepStrand R.code R.env m s = .next m₂ e) :
    ∀ y ∈ m₂.strands, Clear R m₂.store y.frames := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact pending_clear reach old hend hs hp hss
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, _, _⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, pendingWindows, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
          have S : Hold.RowStep R m st f callers store ctl M1 fn j b node :=
            ⟨mem, hfr, hmode, shape.redirect, hp, rf,
              fun a x hpr => row_roots reach (hold_inv reach) running res rf hfr hpr, hM1s, hM1t, hM1c⟩
          exact control_clear reach run reach' agree ended old running hfr res S
            (HostCalls.supplied_counts (funext hM1c) (HostCalls.supplied_at reach.1 running hcomp hex)) hss
    · obtain ⟨st', hstr, hid, _, _, _, hfr', _⟩ := joining_out hend hs hcomp hexh hp hmode hfr hss
      refine still_clear (st := st) old mem hstr hid
        (StackOrder.joining_store hend hs hcomp hexh hp hmode .refl (StackOrder.result_plain reach) hss) fun held => ?_
      rw [hfr] at held
      rw [hfr']
      exact held.head (f' := { g with point := next }) rfl
    · have store : m₂.store = m.store := StackOrder.atomic_store hend hs hcomp hexh hp hmode hss
      obtain ⟨st', hstr, hid, _, hcase⟩ :=
        atomic_out hend hs hcomp hexh hp hmode hfr hss
      refine still_clear (st := st) old mem hstr hid (by rw [store]; exact .refl) fun held => ?_
      rcases hcase with ⟨_, hfr', _⟩ | ⟨_, _, hfr', _⟩
      · rw [hfr']
        exact held
      · rw [hfr] at held
        rw [hfr']
        exact held.head (f' := { g with point := next }) rfl
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem hmode
      exact still_clear (st := st) old mem (resumed_strands hend hs hcomp hexh hp hfr hmode hss) rfl
        (.resume .refl hend hs hcomp hexh hp hmode vals given hss) fun held => held

/-- At every machine of an agreed run no place a frame writes on its return
covers a key set that a valid reference of a frame below it depends on. -/
theorem savedClear (reach : R.Reached m) (run : R.AgreedRun m) :
    m.ended = none → ∀ y ∈ m.strands, Clear R m.store y.frames := by
  induction run with
  | start _ _ =>
    intro _ y hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    exact List.pairwise_singleton _ _
  | @step m m' src run step agree _ _ old =>
    intro ended
    have here : R.Reached m := reach.before (reaches_of_agreed run) step
    have goes := step
    have there := reach
    cases here.2.2.1.steps goes with
    | shift sh =>
      have old := old here sh.live
      have kept : ∀ y ∈ m.strands, Clear R m'.store y.frames := fun y hy =>
        (old y hy).keep fun g hg x w ts saved _ => by
          rwa [sh.bindings here.2.2.1 hy (List.mem_of_mem_tail hg) x] at saved
      intro y hy
      rcases sh.mem hy with rfl | ⟨before, _⟩
      · have own := kept sh.st (List.mem_of_find?_eq_some sh.found)
        rw [sh.frames] at own
        exact own.head (f' := { sh.f with point := sh.pt, origin := sh.origin }) rfl
      · exact kept y before
    | honest step => ?_
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m s = some m' := step
      obtain ⟨u, e, hu⟩ := stepBy_next taken
      have eq : m' = commit u e := by
        have next := taken
        unfold stepBy at next
        simp only [hu] at next
        split at next
        · exact (Option.some.inj next).symm
        · cases next
      rw [eq] at there agree ended ⊢
      have live : m.ended = none := (stepStrand_next_shape hu).1
      have kept := step_clear (m₂ := u) here run there agree ended (old here live) hu
      exact kept
    | host s =>
      obtain ⟨st, k, dest, writes, next, live, _, mem, _, _, _, strands⟩ := HostCalls.produced_strands step
      exact still_clear (st := st) (old here live) mem strands rfl
        (.production .refl step fun x k d ws n hx mode =>
          (HostCalls.supplied_waiting here.1 here.2.2.1 (List.mem_of_find?_eq_some hx) mode).1) fun held => held
    | terminate =>
      obtain ⟨_, over, _⟩ := stepAt_terminate step
      rw [over] at ended
      cases ended

/-- The places the running frame saved cover no key set of a caller's valid
references. -/
theorem callers_clear (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} (live : m.ended = none) (hs : m.strand? s = some st)
    (stack : st.frames = f :: callers) :
    ∀ g ∈ callers, ∀ q, RefKey R m.store g q → ∀ d ∈ f.dests, d.covers q = false := by
  have clear := savedClear reach run live st (List.mem_of_find?_eq_some hs)
  rw [stack] at clear
  exact (List.pairwise_cons.mp clear).1

end SavedKeys
end Kernel
