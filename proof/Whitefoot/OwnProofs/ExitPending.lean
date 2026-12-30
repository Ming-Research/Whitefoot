import Whitefoot.OwnProofs.ExitQueue
import Whitefoot.OwnProofs.ExitRoots
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.HostCalls

/-!
# Sources of pending work throughout an execution

A running row begins with an empty queue. A pending step removes just
the first entry. It may prepend work on objects, leaving the suffix
that was queued at the exit or at the last return unchanged.
-/

namespace Kernel.ExitHistory

open Strands

variable {C P Ty : Type} [DecidableEq Ty] {R : SeqRun C P Ty}
  {s : StrandId} {fs : List (Frame P)} {ps qs : List Pending} {p : Pending}
  {m n : Machine P} {st : Strand P} {e : List Effect}

theorem Due.nil : Due R s fs [] := by simp [Due]

private theorem Due.cons (first : DueHead R s fs p ps) (rest : Due R s fs ps) :
    Due R s fs (p :: ps) := by
  intro i head tail eq
  cases i with
  | zero => cases eq; exact first
  | succ i => exact rest i head tail eq

private theorem Due.tail (h : Due R s fs (p :: ps)) : Due R s fs ps :=
  fun i => h (i+1)

private theorem Due.one (h : Due R s fs ps) {o : ObjId}
    (he : endHandle m s o none = .ok (n, qs)) : Due R s fs (qs ++ ps) := by
  simp only [endHandle, ite_self] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact h)
    | (cases he; exact Due.cons (.inl rfl) h)

private theorem Due.many (h : Due R s fs ps) {os : List ObjId}
    (he : endHandles m s os = .ok (n, qs)) : Due R s fs (qs ++ ps) := by
  induction os generalizing m qs with
  | nil => cases he; exact h
  | cons o os ih =>
    simp only [endHandles] at he
    split at he
    · cases he
    · rename_i y ys hy
      split at he
      · cases he
      · rename_i z zs hz
        cases he
        rw [List.append_assoc]
        exact (ih hz).one hy

private theorem Due.complete (h : Due R s fs ps) {os : List ObjId}
    (he : completeStatement m s os = .ok (n, qs)) : Due R s fs (qs ++ ps) := by
  induction os generalizing m qs with
  | nil => cases he; exact h
  | cons o os ih =>
    simp only [completeStatement] at he
    split at he
    · cases he
    · rename_i y ys hy
      split at he
      · cases he
      · rename_i z zs hz
        cases he
        rw [List.append_assoc]
        exact (ih hz).one hy

private theorem Due.released (h : Due R s fs ps) {q : Place} {walk : Owned → List ObjId}
    (he : Kernel.release walk m s q = .ok (n, qs)) : Due R s fs (qs ++ ps) := by
  simp only [Kernel.release] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact h)
    | exact h.many he

private theorem Due.ended (h : Due R s fs ps) {o : ObjId}
    (he : endOfLife m s o none = .ok (n, qs)) : Due R s fs (qs ++ ps) := by
  simp only [endOfLife] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact Due.cons (.inl ⟨_, o, rfl⟩) h)

/-- An end of life that delivers its state owes nothing more. -/
private theorem life_delivered {o : ObjId} {d : Place}
    (he : endOfLife m s o (some d) = .ok (n, qs)) : qs = [] := by
  simp only [endOfLife] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; rfl)

private theorem Due.discarded {a : ActId} {walk : Owned → List ObjId} (id : R.order.home a.1 = s) :
    Due R s [] [.release (discardedResultPlace a) walk, .drop a] :=
  Due.cons (.inr (.inr (.inl ⟨a, rfl, id, rfl, rfl⟩))) (Due.cons ⟨.inl rfl, id, rfl⟩ Due.nil)

/-- What a self-tail transfer owes: the releases of the activation it
replaced, then that activation's end [FN-10]. -/
private theorem Due.replaced {a : ActId} (at_ : ExitFacts.replaced R.order fs a) (id : R.order.home a.1 = s) :
    ∀ (rs : Releases), (∀ i p w qs, rs.drop i = (p, w) :: qs → ∃ x, p.root = .binding a x ∧
        (∀ y, x ≠ entryName y) ∧ (p.path ≠ [] → ∃ q ∈ qs.map Prod.fst, q.root = p.root) ∧
        ∀ g rest, fs = g :: rest → ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
          ∀ t, b.decl? x ≠ some (t, .ref)) →
      Due R s fs (queued rs ++ [.drop a])
  | [], _ => Due.cons ⟨.inr at_, id, rfl⟩ Due.nil
  | (p, w) :: rs, each => by
    obtain ⟨x, root, entry, part, own⟩ := each 0 p w rs rfl
    refine Due.cons (.inr (.inr (.inr ⟨a, x, at_, id, root, entry, fun proper => ?_, own, by simp⟩)))
      (Due.replaced at_ id rs fun i => each (i + 1))
    show ∃ q ∈ pendingPlaces (queued rs ++ [.drop a]), q.root = p.root
    rw [queued_drop_places]
    exact part proper

private def Queues (R : SeqRun C P Ty) (xs : List (Strand P)) :=
  ∀ x ∈ xs, Due R x.id x.frames x.pending

variable {xs : List (Strand P)}

private theorem Queues.set (h : Queues R xs) {x : Strand P} (new : Due R x.id x.frames x.pending) :
    Queues R (setL xs x) := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  let y := if z.id == x.id then x else z
  change Due R y.id y.frames y.pending
  unfold y
  split
  · exact new
  · exact h z hz

private theorem Queues.empty (h : Queues R xs) {x : Strand P} (none : x.pending = []) :
    Queues R (setL xs x) :=
  h.set (by rw [none]; exact Due.nil)

private theorem Queues.start (h : Queues R xs) {x : Strand P} (none : x.pending = []) :
    Queues R (xs ++ [x]) := by
  intro y hy
  rcases List.mem_append.mp hy with old | new
  · exact h y old
  · obtain rfl := List.mem_singleton.mp new
    rw [none]
    exact Due.nil

private theorem Queues.pending (h : Queues R m.strands)
    (due : Due R st.id st.frames (p :: st.pending))
    (step : pendingStep m st p = .next n e) : Queues R n.strands := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      rw [setStrand_strands, release_strands hy]
      apply h.set
      exact due.tail.released hy
    · cases step
  | endOfLife o recv =>
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      rw [setStrand_strands, endOfLife_strands hy]
      apply h.set
      rcases due 0 _ _ rfl with rfl | ⟨_, _, d, rfl, _⟩
      · exact due.tail.ended hy
      · rw [life_delivered hy]
        exact due.tail
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      simp only [setStrand_strands, Machine.dropActivation, Machine.dropActivations, Machine.emit_strands]
      apply h.set
      exact due.tail

private theorem Queues.returned (h : Queues R m.strands) {env : Env} {f : Frame P}
    {callers : List (Frame P)} {r : List Owned} {accs : List Access} {eff : List Effect}
    (empty : st.pending = []) (own : R.order.home st.id = st.id)
    (hc : applyControl env m st f callers (.ret r) accs eff = .next n e) :
    Queues R n.strands := by
  cases callers <;> simp only [applyControl] at hc
  all_goals
    repeat' split at hc
    all_goals first
      | (cases hc; done)
      | (cases hc; rw [Machine.emit_strands]; exact h)
      | (cases hc; rw [setStrand_strands]; apply h.empty; exact empty)
      | (cases hc; rw [setStrand_strands, Machine.lastReturn_strands]; apply h.empty; exact empty)
      | (rename_i hw; have same := lifecycleWrite_strands hw
         cases hc
         rw [setStrand_strands, same]
         apply h.set
         exact Due.discarded ((congrArg R.order.home (by assumption)).trans own))
      | (rename_i hw; have same := writePairs_strands hw
         cases hc
         simp only [setStrand_strands, same, Machine.dropActivation, Machine.dropActivations,
           Machine.emit_strands]
         apply h.empty
         exact empty)

private theorem Queues.control (h : Queues R m.strands) {env : Env} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (empty : st.pending = []) (red : st.redirect = []) (own : R.order.home st.id = st.id)
    (ok : (ctl.realizable || ctl.concurrent) = true)
    (exit : ∀ ends rs next, ctl = .scopeExit ends rs next →
      Due R st.id ({ f with point := next } :: callers) (queued rs))
    (closes : ∀ handle dest next, ctl = .close handle dest next → ExitFacts.closeReceiver R { f with point := next } dest)
    (tail : ∀ entry args rs, ctl = .tail entry args rs →
      Due R st.id
        ({ point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests, origin := f.origin, windows := f.windows } ::
          callers) (queued rs ++ [.drop f.act]))
    (hc : applyControl env m st f callers ctl accs eff = .next n e) : Queues R n.strands := by
  cases ctl
  case goto => rw [goto_strands hc]; apply h.empty; exact empty
  case scopeExit ends rel next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      rw [setStrand_strands]
      have same : (if (ends.map (Root.binding f.act)).isEmpty then m
        else m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))]).strands = m.strands := by
        split
        · rfl
        · exact Machine.emit_strands ..
      rw [same]
      apply h.set
      simp only [empty, List.nil_append, List.map_map, Function.comp_def, Strand.reached_nil red]
      exact exit ends rel next rfl
    · cases hc
  case call => rw [call_strands hc]; apply h.empty; exact empty
  case ret => exact h.returned empty own hc
  case create => rw [ctlCreate_strands hc]; apply h.empty; exact empty
  case start =>
    simp only [applyControl] at hc
    cases hc
    simp only [setStrand_strands, Machine.emit_strands, setCounts_strands]
    apply Queues.empty
    · apply h.start; rfl
    · exact empty
  case join => rw [join_strands hc]; apply h.empty; exact empty
  case joinOne =>
    obtain ⟨_, _, _, _, _, same⟩ := joinOne_strands hc
    rw [same]
    apply h.empty
    exact empty
  case share => rw [ctlShare_strands hc]; apply h.empty; exact empty
  case close handle dest next =>
    obtain ⟨m', pend, closed, _, same⟩ := ctlClose_strands hc
    rw [same]
    apply h.set
    have nothing : (st.pending : List Pending) = [] := empty
    simp only [nothing, List.append_nil, Strand.reached_nil red] at closed ⊢
    rcases close_owes closed with rfl | ⟨o, r, rfl, to⟩
    · exact Due.nil
    · refine Due.cons ?_ Due.nil
      rcases to with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, _, _, rfl, rfl, rfl, closes _ _ _ rfl⟩
  case atomicBegin => rw [(ctlAtomicBegin_strands hc).2]; apply h.empty; exact empty
  case atomicEnd next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y ys he
      cases hc
      rw [setStrand_strands, OwnStep.complete_strands _ he]
      apply h.set
      have base : Due R st.id ({ f with point := next } :: callers) st.pending := by
        rw [empty]
        exact Due.nil
      exact base.complete he
    · cases hc
  case input => rw [ctlInput_strands hc]; apply h.empty; exact empty
  case host =>
    obtain ⟨_, same, _⟩ := ctlHost_strands hc
    rw [same]
    apply h.empty
    exact empty
  case endExecution => rw [ctlEnd_strands hc]; exact h
  case tail entry args rel =>
    rw [tail_strands hc]
    apply h.set
    simp only [empty, List.nil_append, List.map_map, Function.comp_def, Strand.reached_nil red]
    exact tail entry args rel rfl
  all_goals simp [Control.realizable, Control.concurrent] at ok

variable [Code C P]

/-- What `Due.replaced` asks of the releases a self-tail transfer leaves: its
first frame goes on in the function whose bindings they are. -/
private theorem tail_names {K : Machine P → Prop} (reach : R.ReachedWith K m) {f : Frame P}
    (run : R.Running m s st f) {store : Store} {es : List RowEvent} {entry : P}
    {args : List (String × Held)} {rs : Releases} (res : R.result m st f = .ok store es (.tail entry args rs))
    (callers : List (Frame P)) {act : ActId} {dests : List Place} {origin : StrandId} :
    ∀ i p w qs, rs.drop i = (p, w) :: qs → ∃ x, p.root = .binding f.act x ∧ (∀ y, x ≠ entryName y) ∧
      (p.path ≠ [] → ∃ q ∈ qs.map Prod.fst, q.root = p.root) ∧
      ∀ g rest, ({ point := entry, act, dests, origin } : Frame P) :: callers = g :: rest →
        ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ ∀ t, b.decl? x ≠ some (t, .ref) := by
  obtain ⟨fn, _, b, _, _, _, _, hb, _, _, control, each, _⟩ := exit_names reach run res rfl
  intro i p w qs rest
  obtain ⟨x, _, root, entry', part, own⟩ := each i p w qs rest
  refine ⟨x, root, entry', part, fun g below eq => ?_⟩
  obtain ⟨rfl, _⟩ := List.cons.inj eq
  exact ⟨fn, 0, b, (controlMatches_tail control).2.1, hb, own⟩

private theorem Queues.strand (h : Queues R m.strands) {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (step : stepStrand R.code R.env m s = .next n e) : Queues R n.strands := by
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  cases hp : st.pending with
  | cons p ps =>
    have due := h st mem
    rw [hp] at due
    rw [stepStrand_pending hend hs hc hex hp] at step
    exact h.pending (st := { st with steps := st.steps + 1, pending := ps }) due step
  | nil =>
    rcases shape.mode with mode | ⟨g, rest, ids, next, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, _⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, mode⟩
    · rw [stepStrand_row hend hs hc hex hp mode] at step
      unfold rowStep at step
      have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [hr] at step
      cases hfr : st.frames with
      | nil => simp [hfr] at step
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at step
        | ok store es ctl =>
          have run : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm hex⟩, hend, hs, hp, mode, callers, hfr⟩
          simp only [hfr, res] at step
          obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
          rw [res] at hz
          obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok hz
          simp only [stepActs, Bool.and_eq_true] at acts
          have post : Queues R (m.afterRow st.id store es).strands := by
            rw [Machine.afterRow_strands]
            exact h
          refine post.control (st := { st with steps := st.steps + 1, frames := f :: callers })
            hp shape.redirect (reach.2.2.1.home (x := st) mem) (controlMatches_realizable acts.2) ?_ ?_ ?_ step
          · intro ends rs next eq
            subst ctl
            exact scope_due reach run res callers
          · intro handle dest next eq
            subst ctl
            exact close_receiver reach run res
          · intro entry args rs eq
            subst ctl
            rw [Machine.afterRow_counts]
            exact Due.replaced (StackOrder.replaces reach mem hfr rfl)
              ((reached_inv1 reach.1 reach.2.2.1).2 st mem f (by rw [hfr]; exact List.mem_cons_self)).1 rs (tail_names reach run res callers)
    · simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
      split at step
      · rename_i m₃ h₃
        split at step
        · rename_i m₄ h₄
          cases step
          simp only [setStrand_strands, Machine.dropActivations, Machine.emit_strands,
            joinResults_strands _ _ _ h₄, reduceCells_strands _ _ _ _ h₃]
          apply h.empty
          simp [Strand.goto, hfr]
        · cases step
      · cases step
    · simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte,
        atomicStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step
           simp only [setStrand_strands, Machine.emit_strands]
           apply h.empty
           simp [Strand.goto, hfr])
    · rw [resumed_strands hend hs hc hex hp hfr mode step]
      apply h.empty
      exact hp

theorem due_at {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (found : m.strand? s = some st) :
    Due R st.id st.frames st.pending := by
  suffices h : Queues R m.strands from h st (List.mem_of_find?_eq_some found)
  refine reach.invariant (fun m => Queues R m.strands) ?_ ?_
  · intro x hx
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    exact Due.nil
  intro x y src hr _ h step
  have path := hr.2.2.1
  cases path.steps step with
  | shift sh =>
    rw [sh.strands]
    exact h.empty (x := SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) rfl
  | honest step => ?_
  cases src with
  | host =>
    obtain ⟨_, _, _, _, _, _, _, mem, _, _, mode, same⟩ := HostCalls.produced_strands step
    rw [same]
    have idle := HostCalls.idle hr.1 path mem ⟨_, _, _, _, _, mode⟩
    apply h.empty
    exact idle
  | terminate =>
    obtain ⟨_, _, _, same, _⟩ := stepAt_terminate step
    rw [same]
    exact h
  | strand id =>
    change stepBy R.code R.env x id = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      exact h.strand (n := z) hr hs
    · cases step

omit [Code C P] in
private theorem DueBinding.concrete {f : Frame P} {u : Store} {q : Place}
    (h : DueBinding R f q ps) (tracked : Aligned R u f) :
    ExitFacts.bindingRelease R u f q ps := by
  obtain ⟨x, eq, entry, later, _, safe⟩ := h
  refine ⟨x, eq, entry, later, ?_⟩
  intro fn j b a pt body state
  obtain ⟨dead, misses⟩ := safe fn j b a pt body state
  refine ⟨dead, ?_⟩
  intro g hg valid
  obtain ⟨ne, away, awayKeys⟩ := misses g hg valid
  refine ⟨ne, ?_⟩
  intro held ts hv ht
  rw [eq]
  exact (tracked fn j b a pt body state).away hg valid away awayKeys hv ht

theorem pendingOfAligned
    (frames : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
      (m : Machine P) (st : Strand P), R.Reached m → m.ended = none → st ∈ m.strands →
      st.pending ≠ [] → ∀ f ∈ st.frames, Aligned R m.store f) :
    PendingHeadOrigin := by
  intro C P Ty _ _ R m s st head tail reach live found eq
  obtain ⟨mem, id⟩ := strandAt_some found
  have first := due_at reach found 0 head tail eq
  subst s
  cases head with
  | endOfLife | drop => exact first
  | release q walk =>
    rcases first with obj | ⟨f, callers, stack, due⟩ | discarded
    · exact .inl obj
    · have tracked := frames C P Ty R m st reach live mem (by rw [eq]; simp) f (by rw [stack]; simp)
      exact .inr (.inl ⟨f, callers, stack, due.concrete tracked⟩)
    · exact .inr (.inr discarded)

end Kernel.ExitHistory
