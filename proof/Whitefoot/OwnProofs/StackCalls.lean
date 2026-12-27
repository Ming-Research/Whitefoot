import Whitefoot.OwnProofs.CallEntry
import Whitefoot.OwnProofs.ExitFrames
import Whitefoot.OwnProofs.ExitTrace
import Whitefoot.OwnProofs.Narrowing
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.StateRuns

/-!
# The call each frame of a stack remembers

Each frame of each strand of a reached machine remembers the row that called it
(`StackBelow`). A strand's first frame has no reference parameter, so no frame
writes a place rooted at a named constant (`writesNotConstant`) or a place of
a frozen value (`writesNotFrozen`). None of this
asks the program to be sequential.
-/

namespace Kernel

variable {C P Ty : Type}

/-! ## The call saved below each frame

Several nodes may have the same successor. Remember the actual calling
row, its destination and its resume point. Execution can change the
callee's current point while preserving its function, including on a
self transfer. No agreement hypothesis about that earlier row is needed.
The fact is an instance of the induction over a run in `FrameSteps.lean`, so
it holds of the frames of every strand. -/

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m N : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {u v : Store} {t t' : History} {es : List RowEvent}

/-- The row that called a frame saves the frame's destinations and the point
where the frame below it waits. Each reference an entry binding of that
caller holds is as `entries` says, from the store where that row started. A
strand's first frame saves nothing, and its function takes only values: it is
the program's entry or the function a start names. -/
private def CalledBy (R : Realized C P Ty) (entries : Store → ActId → Prop) (fn : Option Nat)
    (dests : List Place) : List (Frame P) → Prop
  | [] => dests = [] ∧ ∀ i b, fn = some i → R.prog[i]? = some b → ∀ x ty, (x, ty, BindMode.ref) ∉ b.params
  | g :: _ =>
    ∃ m s st f store evs entry args,
      R.Reached m ∧ RunningFrame R.code R.env m s st f ∧ f.act = g.act ∧
      R.result m st f = .ok store evs (.call entry args dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = fn ∧ entries m.store g.act

/-- Each reference an entry binding of `a` holds, with its last record, is one
the binding held in `s`. -/
private def EntriesRecorded (u : Store) (t : History) (s : Store) (a : ActId) : Prop :=
  ∀ x k ts support r, lastBind t (.binding a (entryName x)) = some (k, ts, support) →
    ExitHistory.RootPoints u a (entryName x) r →
    ∃ w, s.root? (.binding a (entryName x)) = some w ∧ w.targets = some ts ∧ w.support = support

private theorem CalledBy.mono {p q : Store → ActId → Prop} {fn : Option Nat} {dests : List Place}
    {rest : List (Frame P)} (h : CalledBy R p fn dests rest) (weaken : ∀ g ∈ rest, ∀ s, p s g.act → q s g.act) :
    CalledBy R q fn dests rest := by
  cases rest with
  | nil => exact h
  | cons g gs =>
    obtain ⟨m, s, st, f, store, evs, entry, args, reach, run, act, res, callee, entries⟩ := h
    exact ⟨m, s, st, f, store, evs, entry, args, reach, run, act, res, callee,
      weaken g List.mem_cons_self _ entries⟩

private theorem CalledBy.keep {fn : Option Nat} {dests : List Place} {rest : List (Frame P)}
    (h : CalledBy R (EntriesRecorded u t) fn dests rest)
    (hk : ∀ g ∈ rest, FrameSteps.Holds u t v t' g.act) : CalledBy R (EntriesRecorded v t') fn dests rest := by
  refine h.mono fun g hg s old => ?_
  intro x k ts support r last points
  obtain ⟨selects, quiet⟩ := hk g hg
  exact old x k ts support r ((quiet _).symm.trans last) (selects _ _ points)

omit [Code C P] [DecidableEq Ty] in
private theorem held_eq {v w : Held} {ts : List Place} (hv : v.targets = some ts) (hw : w.targets = some ts)
    (same : v.support = w.support) : v = w := by
  cases v <;> cases w <;> simp_all [Held.targets, Held.support, Held.base, Held.selectors]
  exact List.singleton_inj.mp (hv.trans hw.symm)

/-- The last record of a binding that holds a reference is that reference's. -/
private theorem EntriesRecorded.held (logged : ExitHistory.Logged u t) {s : Store} {a : ActId}
    (h : EntriesRecorded u t s a) : CallScope.EntriesFrom s u a := by
  intro x w ts hr ht
  obtain ⟨k, _, last, _⟩ := logged _ w ts hr ht
  obtain ⟨r, selects⟩ : ∃ r, ExitHistory.Selects ts w.base r := by
    cases w with
    | owned => cases ht
    | ref q =>
      cases ht
      exact ⟨q.root, .inl ⟨q, List.mem_singleton_self q, rfl⟩⟩
    | range b => exact ⟨b.root, .inr ⟨b, rfl, rfl⟩⟩
  obtain ⟨w', hw', targets, support⟩ := h x k ts w.support r last ⟨w, ts, hr, ht, .inl selects⟩
  rw [held_eq ht targets support.symm]
  exact hw'

/-- A row goes on in its function. -/
private theorem row_stays {ctl : Control P} (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl) :
    ∃ fn j, ∃ node : Node Ty, R.nodeOf f.point = some (fn, j) ∧ Strands.ControlStays R.nodeOf fn node ctl := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, _, hn, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  refine ⟨fn, j, node, point,
    Strands.controlMatches_stays (cx := ctxAt R.tc (R.pr fn) b j) hn ?_ acts.2⟩
  intro g k last
  have typed := (callsTyped_at reach.1.2.2.2.1 body (List.mem_of_getElem? hn) (Ev.mem_of_getLast? last)).1
  simp only [evTyped, Bool.and_eq_true, beq_iff_eq] at typed
  exact typed.1

private theorem called_lands {h : List ObjId} {callers : List (Frame P)} {ctl : Control P} {fn j : Nat}
    {node : Node Ty} (point : R.nodeOf f.point = some (fn, j))
    (stays : Strands.ControlStays R.nodeOf fn node ctl)
    (base : CalledBy R (EntriesRecorded u t) ((R.nodeOf f.point).map Prod.fst) f.dests callers) :
    FrameSteps.Lands
      (fun u t _ g rest => CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest)
      (fun u t _ g rest => CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest)
      u t h f callers ctl := by
  have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) →
      CalledBy R (EntriesRecorded u t) ((R.nodeOf n).map Prod.fst) f.dests callers := by
    rintro n ⟨k, hk⟩
    rw [point] at base
    rw [hk]
    exact base
  cases ctl
  case goto n => exact go n stays
  case scopeExit n => exact go n stays
  case call n => exact go n stays.2
  case ret => exact True.intro
  case create kind walk value dest n => exact go n stays
  case start n _ => exact go n stays
  case join n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case joinOne n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case share n => exact go n stays
  case close n => exact go n stays
  case atomicBegin n =>
    obtain ⟨⟨k, hk, _⟩, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case atomicEnd n => exact go n stays
  case input n => exact go n stays
  case host n => exact go n stays
  case endExecution => exact True.intro
  all_goals exact stays.elim

/-- A call leaves the caller's entry bindings with the references its row
started with. -/
private theorem call_entries_recorded {entry n : P} {args : List (String × Held)} {dests : List Place}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests n)) (after : R.Reached N)
    (store : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) :
    EntriesRecorded N.store N.trace m.store f.act := by
  rintro x k ts support r last ⟨w, us, get, ht, _⟩
  obtain ⟨_, _, last', _⟩ := ExitHistory.recordedAt after _ w us get ht
  rw [last] at last'
  simp only [Option.some.injEq, Prod.mk.injEq] at last'
  obtain ⟨_, rfl, rfl⟩ := last'
  have ne : f.act ≠ (f.origin, (m.counts f.origin).acts) := by
    intro eq
    have lt := (StateRuns.top_frame reach run).2.2
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  refine ⟨w, ?_, ht, rfl⟩
  rw [store] at get
  exact CallScope.EntriesFrom.calls reach run res x w _ (CallScope.EntriesFrom.bind ne args x w _ get ht) ht

/-- The function a start names takes only values [WAIT-2]. -/
private theorem start_values {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es (.start entry args dest n walk)) :
    ∀ i b, (R.nodeOf entry).map Prod.fst = some i → R.prog[i]? = some b →
      ∀ x ty, (x, ty, BindMode.ref) ∉ b.params := by
  obtain ⟨fn, j, _, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b₀, body, _, hn, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  unfold controlMatches at control
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b₀ j) a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [Bool.and_eq_true] at control
  have last := control.2
  split at last
  · rename_i callee _ _ he
    simp only [Bool.and_eq_true] at last
    intro i b eq found x ty mem
    rw [beq_iff_eq.mp last.1.1.1] at eq
    obtain rfl : callee = i := Option.some.inj eq
    have typed := typed_last_event reach.1.2.2.2.1 body hn he
    simp only [evTyped, found, Bool.and_eq_true] at typed
    have own := List.all_eq_true.mp typed.1.2 _ mem
    have ne : (BindMode.ref == BindMode.own) = false := by decide
    exact Bool.false_ne_true (ne.symm.trans own)
  · cases last

/-- The saved call as a fact of the induction over a run. -/
private def callTracking (R : Realized C P Ty) : FrameSteps.Tracking R R.facts where
  At u t _ g rest := CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest
  Wait u t _ g rest := CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest
  Closed _ := True
  keep hk _ k := CalledBy.keep k fun x hx => hk x (List.mem_cons_of_mem _ hx)
  keepWait hk k := CalledBy.keep k fun x hx => hk x (List.mem_cons_of_mem _ hx)
  children _ k := k
  childrenWait _ k := k
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by
    refine ⟨rfl, fun i b eq body x ty mem => ?_⟩
    have point : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    change (R.nodeOf (Code.entry R.code)).map Prod.fst = some i at eq
    rw [point] at eq
    obtain rfl : 0 = i := Option.some.inj eq
    have takes : entryTakesNothing R.prog = true := reach.1.2.2.2.2.2.2.2.2.2.2.1
    have params : b.params = [] := by simpa [entryTakesNothing, body] using takes
    rw [params] at mem
    cases mem
  landing reach run stack res _ input := by
    obtain ⟨_, _, _, point, stays⟩ := row_stays reach run res
    refine called_lands point stays (CalledBy.keep input fun g hg => FrameSteps.row_holds reach run res _ ?_)
    have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
    rw [stack] at order
    have lt := ((List.pairwise_cons.mp order).1 g hg).2
    exact fun eq => Nat.ne_of_lt lt (congrArg Prod.snd eq)
  call := @fun m s st f _ u es entry _ args _ _ reach run _ res _ after store _ => by
    have kept := call_entries_recorded reach run res after store
    exact ⟨m, s, st, f, u, es, entry, args, reach, run, rfl, res, rfl, kept⟩
  start reach run _ res _ _ _ _ := ⟨rfl, start_values reach run res⟩

/-- The saved call of each frame, with the caller's entry references read in
the store `now`. -/
private def Calls (R : Realized C P Ty) (now : Store) : List (Frame P) → Prop
  | [] => True
  | f :: fs => CalledBy R (fun s a => CallScope.EntriesFrom s now a) ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧
      Calls R now fs

private theorem calls_running (logged : ExitHistory.Logged u t) {h : List ObjId} {fs : List (Frame P)}
    (k : FrameSteps.Stack (callTracking R) u t h s fs) : Calls R u fs := by
  induction fs with
  | nil => exact True.intro
  | cons g rest ih =>
    simp only [FrameSteps.Stack] at k
    have saved : CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest := k.1.2.2
    exact ⟨saved.mono fun _ _ _ old => old.held logged, ih k.2⟩

private theorem calls_waiting (logged : ExitHistory.Logged u t) {h h' : List ObjId} {p : P}
    {fs : List (Frame P)} (k : FrameSteps.Stack (callTracking R) u t h s (FrameSteps.resume p fs))
    (top : FrameSteps.WaitTop (callTracking R) u t h' fs) : Calls R u fs := by
  cases fs with
  | nil => exact True.intro
  | cons g rest =>
    simp only [FrameSteps.resume, FrameSteps.Stack] at k
    have saved : CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest := top
    exact ⟨saved.mono fun _ _ _ old => old.held logged, calls_running logged k.2⟩

private theorem reached_calls (h : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands) :
    Calls R m.store st.frames := by
  have logged := ExitHistory.recordedAt h
  have ready := FrameSteps.ready (callTracking R) h live mem
  unfold FrameSteps.Ready at ready
  cases mode : st.mode with
  | run =>
    simp only [mode] at ready
    exact calls_running logged ready
  | joining ids cells p =>
    simp only [mode] at ready
    exact calls_waiting logged ready.2.1 ready.2.2
  | atomic o hd seen p =>
    simp only [mode] at ready
    exact calls_waiting logged ready.2.1 ready.2.2
  | host k' dest writes p produced =>
    simp only [mode] at ready
    exact calls_running logged ready.2

/-- The frames of a strand, each newer than every caller, with the call that
began it: its destinations and the point where its caller waits come from one
execution of the caller's row, and each reference an entry binding of the
caller holds in `now` was there when that row started. -/
def StackBelow (R : Realized C P Ty) (now : Store) : Nat → List (Frame P) → Prop
  | _, [] => True
  | n, f :: fs => f.origin = f.act.1 ∧ f.act.2 < n ∧
    CalledBy R (fun s a => CallScope.EntriesFrom s now a) ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧
    StackBelow R now f.act.2 fs

theorem StackBelow.lt {now : Store} {n : Nat} {fs : List (Frame P)} (h : StackBelow R now n fs) :
    ∀ f ∈ fs, f.act.2 < n := by
  induction fs generalizing n with
  | nil => simp
  | cons g gs ih =>
    rw [StackBelow] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.2.1
    · exact Nat.lt_trans (ih h.2.2.2 f hf) h.2.1

private theorem stackBelow {now : Store} {fs : List (Frame P)} : ∀ {n : Nat},
    fs.Pairwise (fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) → (∀ g ∈ fs, g.origin = g.act.1) →
    (∀ g ∈ fs, g.act.2 < n) → Calls R now fs → StackBelow R now n fs := by
  induction fs with
  | nil => exact fun _ _ _ _ => True.intro
  | cons f fs ih =>
    intro n order origins bound calls
    obtain ⟨below, order⟩ := List.pairwise_cons.mp order
    rw [StackBelow]
    exact ⟨origins f List.mem_cons_self, bound f List.mem_cons_self, calls.1,
      ih order (fun g hg => origins g (List.mem_cons_of_mem _ hg)) (fun g hg => (below g hg).2) calls.2⟩

/-- Each strand of a machine a realized run reaches keeps the calls that began
its frames, in every program. -/
theorem Realized.ReachedWith.stack (h : R.ReachedWith R.facts m) (live : m.ended = none) (hs : m.strand? s = some st) :
    StackBelow R m.store (m.counts st.id).acts st.frames := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  refine stackBelow (StackOrder.activationOrder h mem) (StackOrder.frameOrigin h mem) (fun g hg => ?_)
    (reached_calls h live mem)
  rw [← ExitHistory.frame_ids h live mem g hg]
  exact StackOrder.counted h mem hg

end

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-- A strand's first frame runs a function with no reference parameter, so
its row has no entry and it writes nothing through a reference. -/
theorem StackBelow.bottomWrites {now : Store} {n : Nat} {above : Frame P} (h : R.Reached m)
    (stack : StackBelow R now n [above]) {fa ja : Nat} {ba : Body Ty}
    (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    writeEntryPlaces m.store ba above.act = [] := by
  rw [StackBelow] at stack
  obtain ⟨_, _, saved, _⟩ := stack
  obtain ⟨_, values⟩ := saved
  have rows : rowsOnRefParams R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1.2.1).2).1
  unfold writeEntryPlaces
  apply List.flatMap_eq_nil_iff.mpr
  intro e he
  obtain ⟨t, ht⟩ := rowParameter rows (List.mem_of_getElem? body) he
  exact (values fa ba (by rw [point]; rfl) body _ t ht).elim

/-- No frame of a reached stack writes a place of a kind of root `bad` that a
waiting frame's row covers by writes alone: down the waiting frames, such a
write would be covered by a write of the frame below (`coverHeld`), and the
root frame writes nothing (`StackBelow.bottomWrites`). -/
private theorem writesUncovered (bad : Root → Prop)
    (uncovered : ∀ act opened (writes : List Place) (q : Place), bad q.root →
      coverHeld act opened writes q = writes.any (·.covers q))
    (h : R.Reached m) {now : Store} {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      R.SuspendedAgree m frames holes above callers → StackBelow R now k (above :: callers) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, ¬ bad q.root := by
  intro callers
  induction callers with
  | nil =>
    intro holes above k _ stack fa ja ba point body q hq
    rw [StackBelow.bottomWrites h stack point body] at hq
    cases hq
  | cons g rest ih =>
    intro holes above k agree stack fa ja ba point body q hq root
    obtain ⟨_, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', ja', gpoint, apoint, held⟩ := waits
    rw [point] at apoint
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj apoint)
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, Bool.and_eq_true] at hv
        rw [uncovered _ _ _ q root] at hv
        obtain ⟨q', hq', cq⟩ := List.any_eq_true.mp hv.1.1
        rw [StackBelow] at stack
        rw [(ov_covers_iff.mp cq).1] at root
        exact ih (holes ++ above.dests) g above.act.2 tail stack.2.2.2 fn r bg gpoint gb q' hq' root
      · cases allows

/-- No frame of a reached stack writes a place rooted at a named constant
[CONST-2]. -/
theorem writesNotConstant (h : R.Reached m) {now : Store} {frames : List (Frame P)}
    (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat)
    (agree : R.SuspendedAgree m frames holes above callers) (stack : StackBelow R now k (above :: callers))
    (fa ja : Nat) (ba : Body Ty) (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    ∀ q ∈ writeEntryPlaces m.store ba above.act, ∀ c, q.root ≠ .constant c := by
  intro q hq c root
  refine writesUncovered (fun r => ∃ c, r = .constant c) ?_ h callers holes above k agree stack fa ja ba
    point body q hq ⟨c, root⟩
  rintro act opened writes q ⟨c, root⟩
  simp [coverHeld, root]

/-- No frame of a reached stack writes a place of a frozen value [SHARE-1]. -/
theorem writesNotFrozen (h : R.Reached m) {now : Store} {frames : List (Frame P)}
    (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat)
    (agree : R.SuspendedAgree m frames holes above callers) (stack : StackBelow R now k (above :: callers))
    (fa ja : Nat) (ba : Body Ty) (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    ∀ q ∈ writeEntryPlaces m.store ba above.act, q.root.isFrozen = false := by
  intro q hq
  refine Bool.not_eq_true _ ▸ writesUncovered (fun r => r.isFrozen = true) ?_ h callers holes above k agree
    stack fa ja ba point body q hq
  intro act opened writes q root
  cases e : q.root with
  | frozen o => simp [coverHeld, e]
  | _ => rw [e] at root; cases root

end
end Kernel
