import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.SharesKept
import Whitefoot.OwnProofs.Suspended

/-!
# A shift keeps both invariants

A shift (`SeqRun.Shift`) leaves its frame at the node it was at, under the
valuation it had, and writes nothing but the bindings of the activation it may
begin, which is above every frame of its strand. So no frame reads what it
writes (`Near`), and the two invariants hold of the machine after it
(`shiftsAgree`, `shiftsShare`).
-/

namespace Kernel
namespace ShiftsKeep

open StrandLocal ExitFacts SharesKept

section Heads
variable {C P Ty : Type} [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

omit [DecidableEq Ty] in
/-- The declared types of a stack's roots do not change when its running frame
goes to another point of its node, in another origin. -/
theorem rootTy_head {f : Frame P} {pt : P} {origin : StrandId} {rest : List (Frame P)}
    (node : R.nodeOf pt = R.nodeOf f.point) (store : Store) :
    R.rootTy ({ f with point := pt, origin } :: rest) store = R.rootTy (f :: rest) store := by
  funext r
  cases r with
  | binding a x =>
    unfold SeqRun.rootTy stackRootTy
    cases ha : f.act == a with
    | true => simp [List.find?, ha, node]
    | false => simp [List.find?, ha]
  | state o =>
    unfold SeqRun.rootTy stackRootTy
    simp [List.findSome?_cons, node]
  | _ => rfl

/-- The frames that wait agree alike in a stack of the same declared types,
below a frame of the same point, activation and saved places. -/
theorem suspended_move {frames frames' : List (Frame P)}
    (types : R.rootTy frames' m.store = R.rootTy frames m.store) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above above' : Frame P), above'.point = above.point →
      above'.act = above.act → above'.dests = above.dests → R.SuspendedAgree m frames holes above rest →
      R.SuspendedAgree m frames' holes above' rest
  | [], _, _, _, _, _, _, _ => by simp [SeqRun.SuspendedAgree]
  | g :: rest, holes, above, above', point, act, dests, h => by
    simp only [SeqRun.SuspendedAgree] at h ⊢
    obtain ⟨⟨fn, j, b, a, here, body, state, agree⟩, waits, pending, older⟩ := h
    rw [dests]
    refine ⟨⟨fn, j, b, a, here, body, state, by rw [types]; exact agree⟩, ?_, ?_,
      suspended_move types rest _ g g rfl rfl rfl older⟩
    · unfold SeqRun.WaitsHeldAt at waits ⊢
      rw [point, act, dests]
      exact waits
    · unfold SeqRun.PendingHeld at pending ⊢
      rw [point, dests]
      exact pending

end Heads

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s t : StrandId}
  {o : Strand P} {g : Frame P} {holes releasing : List Place}

/-- A stack agrees under the valuations of machine `m` as under its own, where
each of its frames has at `m'` the valuation it had at `m`. -/
theorem stack_valued {frames : List (Frame P)} (vals : ∀ g ∈ frames, R.val m' g = R.val m g) :
    (R.valuedAt m).StackAgrees m' holes releasing frames ↔ R.StackAgrees m' holes releasing frames := by
  cases frames with
  | nil => simp [SeqRun.StackAgrees]
  | cons f rest =>
    simp only [SeqRun.StackAgrees]
    rw [SeqRun.frameAgreesAt_valuedAt (x := m') (y := m') rfl rfl (vals f List.mem_cons_self),
      SeqRun.suspendedAgree_valuedAt (x := m') (y := m') rfl rfl _ f rest
        fun g hg => vals g (List.mem_cons_of_mem _ hg)]

/-- The roots a strand `t` reads but the bindings of the activation a shift may
begin: those of its strand are of a lower rank. -/
def Near (sh : R.Shift m s m') (t : StrandId) (holding : List ObjId) (r : Root) : Prop :=
  Readable R.order.home t holding r ∧
    (R.order.home sh.next.1 = s → (∀ g ∈ sh.f :: sh.rest, R.order.rank g.act < R.order.rank sh.next) →
      ∀ a x, r = .binding a x → R.order.home a.1 = s → R.order.rank a < R.order.rank sh.next)

theorem near_quiet (here : R.At m) (sh : R.Shift m s m') (holding : List ObjId) :
    OtherStrands.Quiet (Near sh t holding) m m' :=
  OtherStrands.shift_quiet_of here sh fun home above _ near => Nat.lt_irrefl _ (near.2 home above _ _ rfl home)

theorem near_same (here : R.At m) (sh : R.Shift m s m') (holding : List ObjId) :
    SameOn (Near sh t holding) m.store m'.store :=
  OtherStrands.same_of_quiet ((SeqRun.Steps.shift sh).rel here.inv).store (near_quiet here sh holding)

theorem near_walk (reach : R.Reached m) (sh : R.Shift m s m') (holding : List ObjId)
    (ranges : rangesWellFormed m.store = true) : WalkFacts (Near sh t holding) m.store := by
  refine walkFacts_of_closed (ord := R.order) (fun r v ts root targets => ?_) (fun a x q hz hq => ?_) ranges
  · obtain ⟨a, x, rfl⟩ := StackOrder.refsAt reach root targets
    exact ⟨a, x, rfl, StackOrder.targetsAt reach root targets⟩
  · cases q with
    | binding b y =>
      refine .inl ⟨hq.1.trans hz.1, fun home above c z e mine => ?_⟩
      cases e
      exact Nat.lt_of_le_of_lt (accessible.le hq) (hz.2 home above a x rfl (hq.1.symm.trans mine))
    | constant c => exact .inr (NB.constant c)
    | state o => exact .inr (NB.state o)
    | frozen o => exact False.elim hq
    | word o => exact False.elim hq

/-- What a frame reaches and its strand reads is near. -/
theorem near_reach (reach : R.Reached m) (sh : R.Shift m s m') (found : m.strand? t = some o) (mem : g ∈ o.frames)
    (r : Root) (acc : accessible R.order g.act r) (held : stateHeld o.holding r) : Near sh t o.holding r := by
  have ids : R.order.home g.act.1 = t :=
    (ExitHistory.frame_ids reach sh.live (List.mem_of_find?_eq_some found) g mem).trans (ExitOthers.strand_id found)
  refine ⟨readable_of_accessible ids r acc held, fun _ above a x e mine => ?_⟩
  subst e
  have same : t = s := ids.symm.trans (acc.1.symm.trans mine)
  subst same
  obtain rfl := Option.some.inj (sh.found.symm.trans found)
  rw [sh.frames] at mem
  exact Nat.lt_of_le_of_lt (accessible.le acc) (above g mem)

/-- Every strand's stack agrees after a shift, as it stood and valued as
before. -/
theorem stack (reach : R.Reached m) (run : R.AgreedRun m) (after : R.At m') (sh : R.Shift m s m')
    (found : m.strand? t = some o) :
    (R.valuedAt m).StackAgrees m' o.awaited (pendingPlaces o.pending) o.frames := by
  have here := reach.2.2.1
  have old := (stack_valued (R := R) (m := m) fun _ _ => rfl).mpr (run.agree.2 sh.live t o found)
  cases frames : o.frames with
  | nil => simp [SeqRun.StackAgrees]
  | cons f rest =>
    have ranges : rangesWellFormed m.store = true :=
      ranges_at sh.live run.agree found (g := f) (by rw [frames]; exact List.mem_cons_self)
    have quiet := near_quiet (t := t) here sh o.holding
    obtain ⟨new, events, apart⟩ := quiet.events
    rw [← frames]
    exact ExitOthers.stackAgrees_roots (R := R) (v := fun _ g => R.val m g) stateRootsHeld reach sh.live found
      after.wellFormed.2.1
      (near_same here sh o.holding) (near_walk reach sh o.holding ranges) (fun g mem => near_reach reach sh found mem)
      ((quiet.ranges ranges).trans ranges.symm)
      ⟨new, [], by rw [events]; simp, fun e he => (apart e he).1, fun _ h => by cases h⟩
      (fun _ _ _ _ _ _ _ _ _ => .inl rfl) old

/-- What `AllShare` says of a frame holds after a shift, in the stack as it
stood and under the valuation it had. -/
theorem shares (reach : R.Reached m) (run : R.AgreedRun m) (sh : R.Shift m s m') (found : m.strand? t = some o)
    (mem : g ∈ o.frames) : Keeps R (R.val m g) m'.store o.frames g := by
  have same := near_same (t := t) reach.2.2.1 sh o.holding
  have bindings : ∀ g ∈ o.frames, ∀ n, m'.store.root? (.binding g.act n) = m.store.root? (.binding g.act n) :=
    fun g hg _ => same.root _ (near_reach reach sh found hg _ .self trivial)
  exact Keeps.kept reach (ranges_at sh.live run.agree found mem) (.of_same (bindings g mem))
    (fun r named => by
      obtain ⟨reached, held⟩ := named_at reach sh.live found mem named
      exact same.root r (near_reach reach sh found mem r reached held))
    (fun r _ _ => congrFun (rootTy_same bindings) r) (run.share sh.live t o found g mem)

/-- The frame a shift moves on has the valuation it had. -/
theorem head_val (sh : R.Shift m s m') :
    R.val m' { sh.f with point := sh.pt, origin := sh.origin } = R.val m sh.f :=
  sh.vals s _ _ _ _ sh.found sh.now (by rw [sh.frames]; exact List.mem_cons_self) List.mem_cons_self rfl

/-- The frames below it have theirs. -/
theorem rest_val (sh : R.Shift m s m') : ∀ g ∈ sh.rest, R.val m' g = R.val m g := fun g hg =>
  sh.vals s _ _ g g sh.found sh.now (by rw [sh.frames]; exact List.mem_cons_of_mem _ hg)
    (List.mem_cons_of_mem _ hg) rfl

/-- The stack a shift leaves its strand agrees where the one it had does. -/
theorem moved (sh : R.Shift m s m') (kept : (R.valuedAt m).StackAgrees m' holes releasing (sh.f :: sh.rest)) :
    R.StackAgrees m' holes releasing ({ sh.f with point := sh.pt, origin := sh.origin } :: sh.rest) := by
  simp only [SeqRun.StackAgrees] at kept ⊢
  obtain ⟨⟨fn, j, b, a, point, body, state, agree⟩, older⟩ := kept
  have point : R.nodeOf sh.f.point = some (fn, j) := point
  have point' : R.nodeOf sh.pt = some (fn, j) := sh.node.trans point
  refine ⟨⟨fn, j, b, a, point', body, state, ?_⟩, ?_⟩
  · rw [rootTy_head sh.node, head_val sh]
    exact agree
  · have older := (SeqRun.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m') rfl rfl _ sh.f sh.rest
      (rest_val sh)).mp older
    have older := (suspendedAgree_point point point' _ sh.rest).mpr older
    exact suspended_move (rootTy_head sh.node _) sh.rest _ _ _ rfl rfl rfl older

end
end ShiftsKeep

open ShiftsKeep

theorem shiftsAgree : ShiftsAgree := by
  intro C P Ty _ _ R m m' s reach run after sh
  refine ⟨sh.same.2.2.1.trans run.agree.1, fun _ t y found => ?_⟩
  by_cases same : t = s
  · subst same
    obtain rfl := Option.some.inj (sh.now.symm.trans found)
    have kept := stack reach run after sh sh.found
    rw [Strand.awaited_run sh.mode, sh.pending, sh.frames] at kept
    have none_ : pendingPlaces sh.owed = [] := by
      rcases sh.drops with e | ⟨_, e, _⟩ <;> rw [e] <;> rfl
    have awaits : (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin sh.owed).awaited = [] :=
      Strand.awaited_run sh.mode
    rw [awaits]
    show R.StackAgrees m' [] (pendingPlaces sh.owed) _
    rw [none_]
    exact moved sh kept
  · have before : m.strand? t = some y := (sh.others same).symm.trans found
    exact (stack_valued fun g hg => sh.vals t y y g g before found hg hg rfl).mp (stack reach run after sh before)

theorem shiftsShare : ShiftsShare := by
  intro C P Ty _ _ R m m' s reach run sh _ t y found g mem
  by_cases same : t = s
  · subst same
    obtain rfl := Option.some.inj (sh.now.symm.trans found)
    have there : ∀ x ∈ sh.f :: sh.rest, x ∈ sh.st.frames := fun x hx => by
      rw [sh.frames]
      exact hx
    have types : R.rootTy ({ sh.f with point := sh.pt, origin := sh.origin } :: sh.rest) m'.store =
        R.rootTy sh.st.frames m'.store := by
      rw [sh.frames]
      exact rootTy_head sh.node _
    rcases List.mem_cons.mp mem with rfl | hg
    · obtain ⟨⟨fn, j, b, a, G, point, held⟩, prepared⟩ :=
        (shares reach run sh sh.found (there _ List.mem_cons_self)).types types
      refine ⟨⟨fn, j, b, a, G, sh.node.trans point, ?_⟩, fun fn j b point body =>
        prepared fn j b (sh.node.symm.trans point) body⟩
      rw [head_val sh]
      exact held
    · have kept := (shares reach run sh sh.found (there _ (List.mem_cons_of_mem _ hg))).types types
      rw [← rest_val sh g hg] at kept
      exact kept
  · have before : m.strand? t = some y := (sh.others same).symm.trans found
    have kept := shares reach run sh before mem
    rw [← sh.vals t y y g g before found mem mem rfl] at kept
    exact kept

end Kernel
