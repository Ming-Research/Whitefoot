module

public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.FrozenFrames
public import Whitefoot.OwnProofs.OtherStrands
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.OwnProofs.Suspended

/-!
# A shift keeps both invariants

A shift (`SeqRun.Shift`) leaves its frame at the node it was at, and changes
nothing but the bindings of the activation it may begin or end, which is above
every frame of its strand. So no frame reads what it writes (`Near`): what the
invariants say holds after it under the valuations the frames had, and so under
those they have (`SeqRun.capturesKeptOn`). The two invariants hold of the machine
after it (`shiftsAgree`, `shiftsShare`).
-/

@[expose] public section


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
theorem suspended_move [Code C P] {frames frames' : List (Frame P)}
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
begin or end: those of its strand are of a lower rank. -/
def Near (sh : R.Shift m s m') (t : StrandId) (holding : List ObjId) (r : Root) : Prop :=
  Readable R.order.home t holding r ∧
    ∀ u, sh.Changes u → ∀ a x, r = .binding a x → R.order.home a.1 = s → R.order.rank a < R.order.rank u

omit [DecidableEq Ty] in
theorem near_quiet (here : R.At m) (sh : R.Shift m s m') (holding : List ObjId) :
    OtherStrands.Quiet (Near sh t holding) m m' :=
  OtherStrands.shift_quiet_of here sh fun u changes _ near =>
    Nat.lt_irrefl _ (near.2 u changes _ _ rfl changes.1)

omit [DecidableEq Ty] in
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
      refine .inl ⟨hq.1.trans hz.1, fun u changes c z e mine => ?_⟩
      cases e
      exact Nat.lt_of_le_of_lt (accessible.le hq) (hz.2 u changes a x rfl (hq.1.symm.trans mine))
    | constant c => exact .inr (NB.constant c)
    | state o => exact .inr (NB.state o)
    | frozen o => exact .inr (NB.of_frozen rfl)
    | word o => exact False.elim hq

/-- What a frame reaches and its strand reads is near. -/
theorem near_reach (reach : R.Reached m) (sh : R.Shift m s m') (found : m.strand? t = some o) (mem : g ∈ o.frames)
    (r : Root) (nf : r.isFrozen = false) (acc : accessible R.order g.act r) (held : stateHeld o.holding r) : Near sh t o.holding r := by
  have ids : R.order.home g.act.1 = t :=
    (ExitHistory.frame_ids reach sh.live (List.mem_of_find?_eq_some found) g mem).trans (ExitOthers.strand_id found)
  refine ⟨readable_of_accessible ids r nf acc held, fun u changes a x e mine => ?_⟩
  subst e
  have same : t = s := ids.symm.trans (acc.1.symm.trans mine)
  subst same
  obtain rfl := Option.some.inj (sh.found.symm.trans found)
  rw [sh.frames] at mem
  exact Nat.lt_of_le_of_lt (accessible.le acc) (changes.2.1 g mem)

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
    have same := near_same (t := t) here sh o.holding
    have still : FrozenStill R (R.val m) m m' o.frames := by
      refine FrozenFrames.still_named reach run sh.live found
        (fun g hg _ => same.root _ (near_reach reach sh found hg _ rfl .self trivial))
        (fun g hg r nf named => ?_) (.of_all fun _ => sh.root fun _ _ _ eq => nomatch eq) ?_
      · obtain ⟨acc, held⟩ := named_at reach sh.live found hg named
        exact same.root r (near_reach reach sh found hg r nf acc held)
      · obtain ⟨es, trace, separate⟩ :=
          (OtherStrands.shift_quiet_of (Z := Handled m.store) here sh
            (fun _ _ _ ⟨_, _, eq, _⟩ => by cases eq)).events
        exact ⟨es, trace, fun e he => (separate e he).1⟩
    exact ExitOthers.stackAgrees_roots (R := R) (v := fun _ g => R.val m g) stateRootsHeld reach sh.live found
      still after.wellFormed.2.1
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
    fun g hg _ => same.root _ (near_reach reach sh found hg _ rfl .self trivial)
  exact Keeps.kept reach (ranges_at sh.live run.agree found mem) (.of_same (bindings g mem))
    (FrozenFrames.kept_of reach run sh.live (.of_all fun _ => sh.root fun _ _ _ eq => nomatch eq) t o found g mem)
    (fun r nf named => by
      obtain ⟨reached, held⟩ := named_at reach sh.live found mem named
      exact same.root r (near_reach reach sh found mem r nf reached held))
    (fun r _ _ => congrFun (rootTy_same bindings) r) (run.share sh.live t o found g mem)

/-- A stack whose first frame a shift leaves at its node, at another point of
it or as it is, agrees where it does under the valuations it had. -/
theorem landed (reach : R.Reached m) (carries : R.Carries m (.strand s) m') (goes : R.Goes m (.strand s) m') {o' : Strand P} {f : Frame P} {pt : P}
    {origin : StrandId} {rest : List (Frame P)} (found : m.strand? t = some o) (found' : m'.strand? t = some o')
    (before : o.frames = f :: rest) (after : o'.frames = { f with point := pt, origin } :: rest)
    (node : R.nodeOf pt = R.nodeOf f.point)
    (kept : (R.valuedAt m).StackAgrees m' holes releasing (f :: rest)) :
    R.StackAgrees m' holes releasing ({ f with point := pt, origin } :: rest) := by
  simp only [SeqRun.StackAgrees] at kept ⊢
  obtain ⟨⟨fn, j, b, a, point, body, state, agree⟩, older⟩ := kept
  have point : R.nodeOf f.point = some (fn, j) := point
  have point' : R.nodeOf pt = some (fn, j) := node.trans point
  have mem : ∀ g ∈ f :: rest, g ∈ o.frames := fun g hg => by rw [before]; exact hg
  refine ⟨⟨fn, j, b, a, point', body, state, ?_⟩, ?_⟩
  · rw [rootTy_head node]
    exact frameAgrees_of_capturesKept carries (g := f) (g' := { f with point := pt, origin }) reach.2.2.1 goes found
      (mem f List.mem_cons_self) found' after rfl point' body state agree
  · have older := (SeqRun.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m') rfl rfl _ f rest
      fun g hg => (capturesKept_step m m' s carries t t o o' g g reach.2.2.1 goes found
        (mem g (List.mem_cons_of_mem _ hg)) found' rfl).2.2 f rest _ rest before hg after hg).mp older
    have older := (suspendedAgree_point (R := R) (m := m') (f := f) (n := pt) (Strands.fst_eq point' point) _ rest).mpr older
    exact suspended_move (rootTy_head node _) rest _
      { f with point := pt } { f with point := pt, origin } rfl rfl rfl older

end
end ShiftsKeep

open ShiftsKeep

theorem shiftsAgree : ShiftsAgree := by
  intro C P Ty _ _ R m m' s reach run edge goes sh
  have after := reach.2.2.1.tail goes
  refine ⟨sh.same.2.2.1.trans run.agree.1, fun _ t y found => ?_⟩
  by_cases same : t = s
  · subst same
    obtain rfl := Option.some.inj (sh.now.symm.trans found)
    have kept := stack reach run after sh sh.found
    rw [Strand.awaited_run sh.mode, sh.pending, sh.frames] at kept
    have awaits : (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin).awaited = [] :=
      Strand.awaited_run sh.mode
    rw [awaits]
    exact landed reach edge.captures goes sh.found sh.now sh.frames rfl sh.node kept
  · have before : m.strand? t = some y := (sh.others same).symm.trans found
    have kept := stack reach run after sh before
    cases frames : y.frames with
    | nil => simp [SeqRun.StackAgrees]
    | cons f rest =>
      rw [frames] at kept
      exact landed reach edge.captures goes (pt := f.point) (origin := f.origin) before found frames frames rfl kept

theorem shiftsShare : ShiftsShare := by
  intro C P Ty _ _ R m m' s reach run edge goes sh _ t y found g mem
  have wf : rangesWellFormed m'.store = true := by
    obtain ⟨o, g', before, inside⟩ : ∃ (o : Strand P) (g' : Frame P), m.strand? s = some o ∧ g' ∈ o.frames :=
      ⟨sh.st, sh.f, sh.found, by rw [sh.frames]; exact List.mem_cons_self⟩
    have ranges := SharesKept.ranges_at sh.live run.agree before inside
    exact (near_quiet (t := s) reach.2.2.1 sh o.holding).ranges ranges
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
    · obtain ⟨fn, j, b, a, G, point, held⟩ :=
        (shares reach run sh sh.found (there _ List.mem_cons_self)).types types
      have keeps : SharesKept.Keeps R (R.val m sh.f) m'.store
          ({ sh.f with point := sh.pt, origin := sh.origin } :: sh.rest) { sh.f with point := sh.pt, origin := sh.origin } :=
        ⟨fn, j, b, a, G, sh.node.trans point, held⟩
      exact keeps.land reach wf
        (SharesKept.carried (g := sh.f) reach edge.captures goes sh.found sh.now sh.frames rfl rfl (.inl ⟨rfl, rfl⟩))
    · exact ((shares reach run sh sh.found (there _ (List.mem_cons_of_mem _ hg))).types types).land reach wf
        (SharesKept.carried reach edge.captures goes sh.found sh.now sh.frames rfl rfl (.inr ⟨hg, hg⟩))
  · have before : m.strand? t = some y := (sh.others same).symm.trans found
    refine (shares reach run sh before mem).land reach wf ?_
    cases frames : y.frames with
    | nil => rw [frames] at mem; cases mem
    | cons f rest =>
      rw [← frames]
      refine SharesKept.carried reach edge.captures goes before found frames frames rfl ?_
      rw [frames] at mem
      rcases List.mem_cons.mp mem with rfl | hg
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨hg, hg⟩

end Kernel
