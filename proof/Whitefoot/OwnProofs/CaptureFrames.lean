import Whitefoot.OwnProofs.CaptureRun
import Whitefoot.OwnProofs.WholeRuns

/-! # From a frame's selected paths to the assignment of its activation -/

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
      (h.act ∈ waitingActs m → h.act ∈ waitingActs (commit m1 e) → next = R.val m h) := by
  obtain ⟨G, paths⟩ := account.at_frame (R := R) free before run.2.2.1
    (by rw [stack]; exact List.mem_cons_of_mem _ mem) point body state
  have returned := Paths.return_step reach prior run stack res step mem point body state paths
  rw [← remaining] at returned mem
  by_cases waits : h.act ∈ waitingActs (commit m1 e)
  · have no := silent waits
    have both := Paths.account (R := R) (m := m) (reads := reads) (old := R.val m h)
      returned free after found mem point body state (by simp [no]) (.inl rfl)
    exact ⟨_, both.1, both.2, fun _ _ => rfl⟩
  · obtain ⟨frame, operands, renewed⟩ := returned.resume (Realized.ins_of_stateAt body state) shape fresh same
    have both := Paths.account (R := R) (m := m) renewed free after found mem point body state operands frame.update
    exact ⟨_, both.1, both.2, fun _ w => (waits w).elim⟩

end Kernel.CaptureArrival
