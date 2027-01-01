module

public import Whitefoot.ConcurrencyProof.SerialLower
public import Whitefoot.ConcurrencyProof.SerialMember
public import Whitefoot.ConcurrencyProof.LaunchAccesses

/-!
# A step below, from the level above

A step of the level below is taken by a strand that has a strand above to take
it. Outside every open site that is the same strand (`ofBelow`): what its
step uses is outside the sites' regions, so the store above holds the same
there and the strand takes the same step above (`strandAbove`, `hostAbove`).
The starter of an open site runs for the first member that has not completed,
which is not late (`first_early`) and waits for nothing (`member_runs`).

No strand is stuck where the choice is faithful (`ChoiceFaithful`), so what is
left to exclude is a strand that waits, is exhausted or has not its turn
(`goes`).
-/

@[expose] public section


namespace Kernel.SerialAbove

open SerialSites SerialLower
open SerialStep (idSame reachSame modeSame framesSame pendingSame completedSame originSame reachedSame writesSame)

/-! ## A strand that takes a step -/

/-- A strand's next step is defined, is not defined, or, where `w` holds, may
wait. -/
inductive Goes {P : Type} (w : Prop) : StrandStep P → Prop where
  | next (m : Machine P) (e : List Effect) : Goes w (.next m e)
  | stuck (why : String) : Goes w (.stop (.stuck why))
  | waits (r : Wait) (h : w) : Goes w (.stop (.waits r))

section goes
variable {C P : Type} [Code C P] {c : C} {env : Env} {m m' n₁ : Machine P} {s : StrandId} {st y : Strand P}
  {f : Frame P} {fs : List (Frame P)} {accs : List Access} {eff e : List Effect}

omit [Code C P] in
theorem control_goes (ctl : Control P) : Goes False (applyControl env m st f fs ctl accs eff) := by
  cases ctl <;> simp only [applyControl] <;> (repeat' split) <;> first | exact .next _ _ | exact .stuck _

theorem row_goes : Goes False (rowStep c env m st) := by
  unfold rowStep
  split
  · exact .stuck _
  · split
    · exact .stuck _
    · exact control_goes _

omit [Code C P] in
theorem pending_goes (p : Pending) : Goes False (pendingStep m st p) := by
  cases p <;> simp only [pendingStep] <;> (repeat' split) <;> first | exact .next _ _ | exact .stuck _

omit [Code C P] in
theorem atomic_goes {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} :
    Goes True (atomicStep m st o hd seen next) := by
  simp only [atomicStep]
  (repeat' split) <;> first | exact .next _ _ | exact .stuck _ | exact .waits _ trivial

/-- A live strand that is not stuck and waits for nothing takes a step, where
nothing is exhausted. -/
theorem goes (live : m.ended = none) (look : m.strand? s = some y) (active : y.completed = false)
    (room : m.exhausted env = false) (sound : ∀ why, stepStrand c env m s ≠ .stop (.stuck why))
    (joins : ∀ ids cells next, y.mode = .joining ids cells next → y.pending = [] → waitingAtJoin m ids = none)
    (host : ∀ k dest ws next, y.pending = [] → y.mode ≠ .host k dest ws next none)
    (atomic : ∀ o hd seen next r, y.pending = [] → y.mode = .atomic o hd seen next →
      atomicStep m { y with steps := y.steps + 1 } o hd seen next ≠ .stop (.waits r)) :
    ∃ m' e, stepStrand c env m s = .next m' e := by
  have shape : Goes False (stepStrand c env m s) := by
    cases owed : y.pending with
    | cons p rest =>
      rw [stepStrand_pending live look active room owed]
      exact pending_goes _
    | nil =>
      cases mode : y.mode with
      | run =>
        rw [stepStrand_row live look active room owed mode]
        exact row_goes
      | joining ids cells next =>
        have clear := joins ids cells next mode owed
        simp only [stepStrand, live, look, active, room, owed, mode, clear, Bool.false_eq_true, ↓reduceIte]
        (repeat' split) <;> first | exact .next _ _ | exact .stuck _
      | host k dest ws next produced =>
        cases produced with
        | none => exact absurd mode (host k dest ws next owed)
        | some v =>
          simp only [stepStrand, live, look, active, room, owed, mode, Bool.false_eq_true, ↓reduceIte]
          (repeat' split) <;> first | exact .next _ _ | exact .stuck _
      | atomic o hd seen next =>
        rw [stepAtomic live look active room owed mode]
        have shape : Goes True (atomicStep m { y with steps := y.steps + 1 } o hd seen next) := atomic_goes
        have never := fun r => atomic o hd seen next r owed mode
        generalize atomicStep m { y with steps := y.steps + 1 } o hd seen next = r at shape never ⊢
        cases shape with
        | next m' e => exact .next _ _
        | stuck why => exact .stuck _
        | waits r _ => exact absurd rfl (never r)
  generalize stepStrand c env m s = r at shape sound
  cases shape with
  | next m' e => exact ⟨m', e, rfl⟩
  | stuck why => exact absurd rfl (sound why)
  | waits _ h => exact h.elim

omit [Code C P] in
theorem overlap_effects {entries : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (ok : applyControl env m st f fs (.overlap entries cells next) accs eff = .next m' e) : e = eff := by
  simp only [applyControl] at ok
  split at ok <;> cases ok <;> rfl

theorem kind_launch (kind : serialKind c m (.strand s) = .launch) (look : m.strand? s = some y) :
    y.pending = [] ∧ y.mode = .run ∧ ∃ f fs store evs entries cells next, y.frames = f :: fs ∧
      execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.overlap entries cells next) := by
  simp only [serialKind, look] at kind
  cases owed : y.pending with
  | cons p ps => simp [owed] at kind
  | nil =>
    cases mode : y.mode with
    | run =>
      cases frames : y.frames with
      | nil => simp [owed, mode, frames] at kind
      | cons f fs =>
        simp only [owed, mode, frames, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at kind
        split at kind
        · rename_i store evs ctl row
          cases ctl <;> cases kind
          exact ⟨rfl, rfl, f, fs, store, evs, _, _, _, rfl, row⟩
        · cases kind
    | _ => simp [owed, mode] at kind

/-- The row of a strand that takes a step from it is defined. -/
theorem row_of (ok : stepStrand c env m s = .next m' e) (live : m.ended = none) (look : m.strand? s = some y)
    (active : y.completed = false) (room : m.exhausted env = false) (owed : y.pending = []) (mode : y.mode = .run)
    (frames : y.frames = f :: fs) :
    ∃ store evs ctl, execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl ∧
      applyControl env (m.afterStampedRow y.id store evs (rowStamp c m store y f fs ctl))
        (windowStrand { y with steps := y.steps + 1 } fs ctl (windowBoundary c m.store store y f fs ctl))
        f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
          .next m' e := by
  rw [stepStrand_row live look active room owed mode] at ok
  have ok' := ok
  unfold rowStep at ok'
  split at ok'
  · cases ok'
  rename_i g gs same
  have same : y.frames = g :: gs := same
  obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans same)
  split at ok'
  · cases ok'
  rename_i store evs ctl row
  have row : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl := row
  exact ⟨store, evs, ctl, row, (rowStep_of (st := { y with steps := y.steps + 1 }) same row).symm.trans ok⟩

end goes

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m m' m₁ n n' u : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {st x y w : Strand P}
  {later : List (Strand P)} {e : List Effect} {f : Frame P} {fs : List (Frame P)} {below : Store}
  {evs : List RowEvent} {ctl : Control P} {s z : StrandId} {k : MemberKey}

/-! ## A strand outside every open site -/

/-- A row of a step the level below takes runs above with the same events and
the same control. -/
theorem rowAbove (h : Mover c env J T L m n os x) (hy : m.strand? x.id = some y) (bare : y.bare = x.bare)
    (step : stepBy c (env.below L) m x.id = some m') (owed : x.pending = []) (mode : x.mode = .run)
    (frames : x.frames = f :: fs)
    (low : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok below evs ctl) :
    ∃ above, RowPair c m n os x y f above below evs ctl := by
  have b := h.between
  have reach := h.pair.inside.reaches
  have all : Everywhere (P := P) c (env.below L) J T := everywhere h.faithful L
  have ordM := all.ordinary reach h.endM
  have id : y.id = x.id := idSame bare
  have memM := List.mem_of_find?_eq_some hy
  have okM := ordM.strands y memM
  have frameM := okM.frames f (by rw [framesSame bare, frames]; exact List.mem_cons_self)
  obtain ⟨_, _, after⟩ := all m' (reach.tail (s := .strand x.id) step)
  have sources := after.faithful.stayLocal.1 m y f fs below evs ctl ⟨reach, m', by rw [id]; exact step, .refl _⟩
    memM ((modeSame bare).trans mode) ((pendingSame bare).trans owed) ((framesSame bare).trans frames) low
  have locM := Ordinary.RowLocal.ofSources sources ordM.refs (by rw [frameM.act]; exact frameM.same) okM.copies
  have side : ∀ {z : StrandId}, Ordinary.Same m y.id z → Ordinary.Same n x.id z := by
    intro z same t ctx
    rw [← id]
    exact same t (b.context.mpr ctx)
  have overAny : ∀ {z : StrandId} {p : Place}, Ordinary.Local m z p → Ordinary.Local n z p :=
    fun loc act name root t ctx => loc act name root t (b.context.mpr ctx)
  have over : ∀ p, Ordinary.Local m y.id p → Ordinary.Local n x.id p :=
    fun p loc act name root => side (loc act name root)
  have valid : ∃ s, Ordinary.Refs n s ∧ ∀ e ∈ evs, e.validOrigin s f.act = true := by
    obtain ⟨s, refs, fine⟩ := locM.valid
    refine ⟨s, fun r h mem p hp => ?_, fine⟩
    obtain ⟨act, name, eq, loc⟩ := refs r h mem p hp
    exact ⟨act, name, eq, overAny loc⟩
  have named : Ordinary.RowLocal n x f evs ctl :=
    ⟨side locM.frame, valid, fun p hp => over p (locM.places p hp), fun p hp => over p (locM.control p hp),
      fun v hv p hp => over p (locM.passing v hv p hp)⟩
  have away : ∀ a ∈ RowEvent.accesses evs, ∀ o ∈ os, ¬ o.region a.place.root := by
    intro a ha o ho
    obtain ⟨st, g, cut⟩ := h.apart ho
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp ha
    have listed : a.place ∈ RowEvent.places evs := by
      cases e with
      | refBind => cases eq
      | access a' v =>
        cases eq
        exact List.mem_flatMap.mpr ⟨_, he, List.mem_cons_self⟩
    exact g.untouched b.ordinary h.look h.active cut (named.places a.place listed) (by
      rw [← reachSame bare]
      exact row_held low a ha)
  obtain ⟨above, run, actsM, actsN, keep⟩ :=
    FrameReads.rowAlike _ low fun a ha => (outside_reads h.holds (away a ha)).symm
  exact ⟨above, by rw [← reachSame bare]; exact run, low,
    fun r off => (keep ⟨r, []⟩ (outside_reads (p := ⟨r, []⟩) h.holds off).symm).get, ⟨actsN, actsM⟩, named⟩

/-- An object held above is held below by the strand with the same id. -/
theorem held_below (b : Between c env J T L m n u os) (mem : w ∈ u.strands) {i : ObjId} (held : i ∈ w.holding) :
    ∃ v ∈ m.strands, v.id = w.id ∧ i ∈ v.holding := by
  have look := b.ordinary.index.lookup w mem
  have none : u.levelMember L w.id = false := by
    cases l : u.levelMember L w.id with
    | false => rfl
    | true =>
      obtain ⟨k, taken, _⟩ := level_member.mp l
      rw [(b.state.get look).empty (b.state.member look taken)] at held
      cases held
  obtain ⟨v, hv, _⟩ := b.record none look
  exact ⟨v, List.mem_of_find?_eq_some hv, Lineage.foundId hv, by rw [b.holding hv look]; exact held⟩

/-- The strand takes its step above where it takes one below. -/
theorem strandAbove (h : Mover c env J T L m n os x)
    (step : stepAt c (env.below L) m (.strand x.id) = some m') :
    ∃ n', stepAt c (env.below (L + 1)) n (.strand x.id) = some n' := by
  have b := h.between
  obtain ⟨m₁, e, low, turn, _⟩ := FrameSample.stepAt_next step
  obtain ⟨y, hy, bare⟩ := h.record
  have ly : y.completed = false := (completedSame bare).trans h.active
  have clear : ∀ ids cells next, x.mode = .joining ids cells next → x.pending = [] → waitingAtJoin n ids = none :=
    fun ids cells next mode owed => waiting_of_clear (h.idle ids cells next mode owed)
  have stays : ((StepSource.strand x.id).under L n).concerns = x.id := by
    simp [StepSource.under, h.kept.1, StepSource.concerns]
  obtain ⟨_, _, ⟨roomN, roomM⟩, turns⟩ := serialTurnKept C P Q c env J T L m n (.strand x.id) h.faithful h.pair
    (fun _ eq => by cases eq) ⟨x, h.look, h.active, clear⟩
    (by rw [show n.originOf (StepSource.strand x.id).concerns = x.origin by
          simp [Machine.originOf, StepSource.concerns, h.look]]
        exact h.early)
  rw [stays] at turns
  obtain ⟨n₁, e', high⟩ := goes (c := c) (env := env.below (L + 1)) h.live h.look h.active roomN
    ((h.faithful _ n (env.below_within _) b.reach).2 x.id) clear
    (fun k dest ws next owed mode => by
      have owed' := (pendingSame bare).trans owed
      have mode' := (modeSame bare).trans mode
      simp [stepStrand, h.endM, hy, ly, roomM, owed', mode'] at low)
    (fun o hd seen next r owed mode waits => by
      have owed' := (pendingSame bare).trans owed
      have mode' := (modeSame bare).trans mode
      rw [stepAtomic h.endM hy ly roomM owed' mode'] at low
      obtain ⟨r', stop⟩ := SerialStep.atomicWaits (a := { y with steps := y.steps + 1 })
        (b := { x with steps := x.steps + 1 }) h.like (by
          show ({ y with steps := 0 } : Strand P) = { x with steps := 0 }
          exact bare) (fun busy => by
          obtain ⟨i, named, taken⟩ := List.any_eq_true.mp busy
          obtain ⟨w, hw, test⟩ := List.any_eq_true.mp taken
          simp only [Bool.and_eq_true, bne_iff_ne] at test
          obtain ⟨v, hv, id, held⟩ := held_below b hw (List.contains_iff_mem.mp test.2)
          refine List.any_eq_true.mpr ⟨i, named, List.any_eq_true.mpr ⟨v, hv, ?_⟩⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨by rw [id]; exact test.1, List.contains_iff_mem.mpr held⟩) (h.tested mode) h.live_roots waits
      rw [low] at stop
      cases stop)
  have same : e' = e := by
    have rows : ∀ {f : Frame P} {fs : List (Frame P)} {above evs ctl}, x.pending = [] → x.mode = .run →
        x.frames = f :: fs → execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl →
        ∃ below, RowPair c m n os x y f above below evs ctl := by
      intro f fs above evs ctl owed mode frames row
      obtain ⟨below, evs', ctl', row', _⟩ := row_of low h.endM hy ly roomM ((pendingSame bare).trans owed)
        ((modeSame bare).trans mode) ((framesSame bare).trans frames)
      obtain ⟨above', pair⟩ := rowAbove h hy bare step owed mode frames row'
      have eq := row.symm.trans pair.high
      cases eq
      exact ⟨below, pair⟩
    by_cases launch : serialKind c n (.strand x.id) = .launch ∧ x.origin.length = L
    · obtain ⟨owed, mode, f, fs, above, evs, entries, cells, next, frames, row⟩ := kind_launch launch.1 h.look
      obtain ⟨below, pair⟩ := rows owed mode frames row
      obtain ⟨_, _, _, row₁, ctl₁⟩ := row_of high h.live h.look h.active roomN owed mode frames
      obtain ⟨_, _, _, row₂, ctl₂⟩ := row_of low h.endM hy ly roomM ((pendingSame bare).trans owed)
        ((modeSame bare).trans mode) ((framesSame bare).trans frames)
      cases row.symm.trans row₁
      cases pair.low.symm.trans row₂
      exact (overlap_effects ctl₁).trans (overlap_effects ctl₂).symm
    · obtain ⟨_, low', _⟩ := h.stepOf high (fun f fs above evs ctl y' owed mode frames row hy' => by
        obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
        exact rows owed mode frames row) roomM fun kind => .inl fun level => launch ⟨kind, level⟩
      cases low.symm.trans low'
      rfl
  refine ⟨_, FrameSample.stepAt_of high ?_⟩
  rw [same]
  exact (turns e).symm.trans turn

omit [Code C P] in
/-- The places of writes that are defined are admitted. -/
theorem pairs_admitted {hs : List ObjId} : ∀ {ps : List (Place × Held)} {a b : Machine P},
    writePairs a s hs ps = .ok b → ∀ q ∈ ps, ({ kind := .write, place := q.1 } : Access).admitted hs = true
  | [], _, _, _ => fun _ h => by cases h
  | (p, v) :: ps, a, b, ok => by
    rw [writePairs] at ok
    split at ok
    case h_2 => cases ok
    rename_i r first
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp only [lifecycleWrite] at first
      split at first
      · rename_i defined _
        exact (Bool.and_eq_true_iff.mp defined).2
      · cases first
    · exact pairs_admitted ok q hq

/-- The host produces the strand's outcome above where it does below. -/
theorem hostAbove (h : Mover c env J T L m n os x) (step : stepAt c (env.below L) m (.host x.id) = some m') :
    ∃ n', stepAt c (env.below (L + 1)) n (.host x.id) = some n' := by
  obtain ⟨y, hy, bare⟩ := h.record
  have clear : ∀ ids cells next, x.mode = .joining ids cells next → x.pending = [] → waitingAtJoin n ids = none :=
    fun ids cells next mode owed => waiting_of_clear (h.idle ids cells next mode owed)
  obtain ⟨_, _, ⟨roomN, _⟩, turns⟩ := serialTurnKept C P Q c env J T L m n (.host x.id) h.faithful h.pair
    (fun _ eq => by cases eq; exact h.kept.1) ⟨x, h.look, h.active, clear⟩
    (by rw [show n.originOf (StepSource.host x.id).concerns = x.origin by
          simp [Machine.originOf, StepSource.concerns, h.look]]
        exact h.early)
  have turns : ∀ e, stepInTurn (env.below L) m x.id e = stepInTurn (env.below (L + 1)) n x.id e := turns
  simp only [stepAt] at step ⊢
  split at step
  case isFalse => cases step
  have may : n.hostMay (env.below (L + 1)) = true := by
    unfold Machine.hostMay
    rw [h.live, roomN]
    rfl
  rw [ite_eq_left may]
  unfold produceStep at step
  rw [hy] at step
  dsimp only at step
  split at step
  case h_2 => cases step
  rename_i k dest ws next mode
  split at step
  case isFalse => cases step
  rename_i allowed
  split at step
  case h_2 => cases step
  rename_i r made
  cases step
  have made' : ∃ r', writePairs (m.emit x.id [.hostProduce k ((env.below L).inputs.hostOutcome y.origin k)
      (((ws.map y.reached).zip ((env.below L).inputs.hostWrites y.origin k)).map Prod.snd)]) x.id y.writes
      ((ws.map y.reached).zip ((env.below L).inputs.hostWrites y.origin k)) = .ok r' := by
    unfold produce at made
    generalize writePairs _ _ _ _ = result at made ⊢
    cases result with
    | error => cases made
    | ok r' => exact ⟨r', rfl⟩
  obtain ⟨r', wrote⟩ := made'
  obtain ⟨_, places, _⟩ := h.ok.host _ _ _ _ _ ((modeSame bare).symm.trans mode)
  obtain ⟨_, _, _, wrote', _⟩ := FrameReads.writesAlike _
    (n := n.emit x.id [.hostProduce k ((env.below L).inputs.hostOutcome y.origin k)
      (((ws.map y.reached).zip ((env.below L).inputs.hostWrites y.origin k)).map Prod.snd)]) (by
    intro q hq
    rw [FrameStep.emit_store, FrameStep.emit_store]
    refine (outside_reads h.holds ?_).symm
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.of_mem_zip hq).1
    have admitted := pairs_admitted wrote q hq
    rw [← eq] at admitted ⊢
    rw [reachedSame bare, writesSame bare] at admitted
    rw [reachedSame bare]
    exact h.admits (places p hp) admitted) wrote
  have modeX : x.mode = .host k dest ws next none := (modeSame bare).symm.trans mode
  have allowed' : (!x.completed && stepInTurn (env.below (L + 1)) n x.id [.host]) = true := by
    rw [← completedSame bare, ← turns]
    exact allowed
  unfold produceStep
  rw [h.look]
  dsimp only
  rw [modeX]
  dsimp only
  rw [ite_eq_left allowed', ← writesSame bare, ← reachedSame bare, ← originSame bare]
  have run : ∀ e, produce n x.id y.writes k ((env.below (L + 1)).inputs.hostOutcome y.origin k)
      ((ws.map y.reached).zip ((env.below (L + 1)).inputs.hostWrites y.origin k)) ≠ .error e := by
    intro e bad
    unfold produce at bad
    rw [show writePairs (n.emit x.id [.hostProduce k ((env.below (L + 1)).inputs.hostOutcome y.origin k)
      (((ws.map y.reached).zip ((env.below (L + 1)).inputs.hostWrites y.origin k)).map Prod.snd)]) x.id y.writes
      ((ws.map y.reached).zip ((env.below (L + 1)).inputs.hostWrites y.origin k)) = _ from wrote'] at bad
    cases bad
  generalize produce n x.id y.writes k ((env.below (L + 1)).inputs.hostOutcome y.origin k)
    ((ws.map y.reached).zip ((env.below (L + 1)).inputs.hostWrites y.origin k)) = result at run ⊢
  cases result with
  | error e => exact absurd rfl (run e)
  | ok r => exact ⟨_, rfl⟩

/-! ## A strand below and the one above -/

/-- A strand that is no member of a site of the level is under no member of an
open one. -/
theorem not_under (b : Between c env J T L m n u os) (look : u.strand? x.id = some x)
    (none : u.levelMember L x.id = false) (ho : o ∈ os) (hz : z ∈ o.ids) : ¬ z <+: x.id := by
  intro pre
  obtain ⟨st, w, _⟩ := b.waiter ho
  obtain ⟨t, ht, member⟩ := w.present z hz
  obtain ⟨i, eq⟩ := w.members z hz
  cases free : x.member with
  | false =>
    obtain ⟨t', ht', free'⟩ := b.state.contexts x look free z ⟨t, ht⟩ pre
    obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
    rw [member] at free'
    cases free'
  | true =>
    obtain ⟨k, taken⟩ := b.state.marked x look free
    obtain ⟨site, occ, starts⟩ := launched b.all b.path.reaches b.live _ _ taken
    have chosen := (Bool.and_eq_true_iff.mp occ.2.2.2.2.2.2.1).2
    have short : k.origin.length < L + 1 := by
      rw [starts.1]
      exact of_decide_eq_true chosen
    have edge := starts.2.2.2.2.1
    have len := Lineage.lengthLe pre
    rw [eq, edge] at len
    simp only [List.length_append, List.length_cons, List.length_nil, w.level] at len
    have level : k.origin.length = L := by omega
    rw [level_member.mpr ⟨k, taken, level⟩] at none
    cases none

/-- The strand of a step below that is no open site's starter takes a step
outside every open site above. -/
theorem ofBelow (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (sites : n.LevelSites c env T L os) (holds : m.LevelAt L n os) (live : n.ended = none)
    (look : m.strand? s = some y) (ly : y.completed = false)
    (idle : ∀ js cells next, y.mode = .joining js cells next → y.pending = [] → Lineage.Clear m js)
    (early : ¬ AfterIncomplete m y.origin) (free : ∀ o ∈ os, o.site.starter.id ≠ s) :
    ∃ x, x.id = s ∧ Mover c env J T L m n os x := by
  have b : Between c env J T L m n n os :=
    ⟨everywhere faithful _, pair.outside, live, .refl n, pair.outside.reaches, sites, holds⟩
  obtain ⟨none, x, hx, _⟩ := b.back look
  have same := b.plain none free
  rw [look, hx] at same
  have same : y.bare = x.bare := Option.some.inj same
  have idx : x.id = s := Lineage.foundId hx
  have gx := Lineage.lookupSelf hx
  have lx : x.completed = false := (completedSame same).symm.trans ly
  have none' : n.levelMember L x.id = false := by rw [idx]; exact none
  refine ⟨x, idx, faithful, pair, sites, holds, live, gx, lx, fun o ho => ⟨fun e => free o ho (e.symm.trans idx),
    fun z hz => not_under b gx none' ho hz⟩, ?_, ?_⟩
  · rintro js cells next mode pending j hj ⟨t, ht, lt⟩
    have clear := idle js cells next ((modeSame same).trans mode) ((pendingSame same).trans pending) j hj
    cases l : n.levelMember L j with
    | true =>
      obtain ⟨o', ho', id⟩ := sites.covers x (List.mem_of_find?_eq_some hx) j l (by
        rw [mode]
        exact List.contains_iff_mem.mpr hj)
      exact free o' ho' (id.trans idx)
    | false =>
      obtain ⟨y', hy', agree⟩ := b.record l ht
      exact clear ⟨y', hy', agree.completed.trans lt⟩
  · intro late
    refine early ?_
    rw [originSame same]
    refine b.late_below late fun z k taken level pre => ?_
    obtain ⟨o', ho', listed, sub, _⟩ := b.under gx lx taken level pre
    exact not_under b gx none' ho' listed sub

/-! ## The member that runs -/

/-- A member of an open site that waits for its join is among those the
starter waits for. -/
theorem sibling_listed (b : Between c env J T L m n u os) (w : Waiter L o u st) (gx : u.strand? x.id = some x)
    (lx : x.completed = false) (taken : Lineage.Taken u x.id k) (edge : ∃ i, x.id = st.origin ++ [i]) :
    x.id ∈ o.ids := by
  obtain ⟨site, _, _, _, parent, ids, wait⟩ := b.state.launch x gx lx k taken
  obtain ⟨i, eq⟩ := edge
  obtain ⟨_, j, eq'⟩ := wait.edge (b.state.get wait.lookup)
  have origins := (Lineage.sameEdge (eq.symm.trans eq')).1
  have own := (b.state.get wait.atParent).owner
  rw [← origins] at own
  have same := own.unique (b.state.get w.look).owner ⟨_, wait.atParent⟩ ⟨_, w.look⟩
  have found := wait.atParent
  rw [same, w.look] at found
  obtain rfl := Option.some.inj found
  rw [← (Mode.joining.inj (wait.mode.symm.trans w.mode)).1]
  exact wait.listed

/-- The first member that has not completed is not late: its starter is not,
and no member before it is left. -/
theorem first_early (b : Between c env J T L m n u os) (ho : o ∈ os) (rest : (o.split n).2 = x :: later) :
    x.id ∈ o.ids ∧ u.strand? x.id = some x ∧ x.completed = false ∧
      (∃ k, Lineage.Taken u x.id k ∧ k.origin.length = L) ∧
      ¬ AfterIncomplete u x.origin := by
  obtain ⟨st, w, _⟩ := b.waiter ho
  obtain ⟨listed, lookN⟩ := split_mem (o := o) (n := n) (x := x) (.inr (by rw [rest]; exact List.mem_cons_self))
  have eqs := rest
  rw [split_eq] at eqs
  have cut : (o.ids.filterMap n.strand?).dropWhile (·.completed) = x :: later := eqs
  have lx : x.completed = false := first_drop cut
  have gx : u.strand? x.id = some x := (b.stands.look _).trans lookN
  obtain ⟨t, ht, member⟩ := w.present _ listed
  obtain rfl : x = t := Option.some.inj (gx.symm.trans ht)
  obtain ⟨kx, takenX⟩ := b.state.marked x gx member
  obtain ⟨i, eqx⟩ := w.members _ listed
  obtain ⟨i', eqx'⟩ := key_child b.all b.path.reaches b.live takenX
  have originX : kx.origin = st.origin := (Lineage.sameEdge (eqx'.symm.trans eqx)).1
  refine ⟨listed, gx, lx, ⟨kx, takenX, by rw [originX]; exact w.level⟩, ?_⟩
  rintro ⟨k, ⟨p, pre, mem⟩, taken, z, k', t, mem', taken', origin, site, index, look, un⟩
  obtain ⟨p', hp', _⟩ := b.state.taken p k ⟨mem, taken⟩
  have sub := (b.state.get gx).owner.longest p ⟨p', hp'⟩ pre
  rw [eqx] at sub
  rcases Lineage.lastChild sub with above | eq
  · obtain ⟨_, _, facts⟩ := b.all u b.path.reaches
    refine SerialJoins.joining_not_late facts b.live b.path st.id st _ _ _ w.look w.live w.mode ?_
    rw [show u.originOf st.id = st.origin by simp [Machine.originOf, w.look]]
    exact ⟨k, ⟨p, above, mem⟩, taken, z, k', t, mem', taken', origin, site, index, look, un⟩
  · rw [← eqx] at eq
    subst eq
    obtain ⟨a, _, first, second⟩ := LaunchAccesses.sharedLaunch b.path.reaches mem mem' taken taken' origin.symm
      site.symm
    have idz : t.id = z := Lineage.foundId look
    have gz := Lineage.lookupSelf look
    have edge := first.2.2.2.2.1
    have edge' := second.2.2.2.2.1
    have originK : k.origin = st.origin := (Lineage.sameEdge (edge.symm.trans eqx)).1
    have listed' : t.id ∈ o.ids := sibling_listed b w gz un (k := k') (by rw [idz]; exact ⟨mem', taken'⟩)
      ⟨_, by rw [idz, edge', origin, originK]⟩
    have inside : t ∈ (o.ids.filterMap n.strand?).dropWhile (·.completed) :=
      kept_drop (List.mem_filterMap.mpr ⟨t.id, listed', (b.stands.look _).symm.trans gz⟩) un
    rw [cut] at inside
    rcases List.mem_cons.mp inside with same | after
    · rw [← same, idz, edge'] at edge
      have number := (Lineage.sameEdge edge).2
      rw [origin] at number
      omega
    · obtain ⟨_, _, wait, _⟩ := SerialMember.waits_under b w listed gx lx takenX
      have up := ids_ascend b.all b.path.reaches b.live gx lx takenX (by rw [wait.starter]; exact wait.lookup) w.mode
      have ordered : (o.ids.filterMap n.strand?).Pairwise
          fun a b => ∃ o i j, i < j ∧ a.id = o ++ [i] ∧ b.id = o ++ [j] := by
        refine List.Pairwise.filterMap n.strand? (fun a b r v hv w hw => ?_) up
        obtain ⟨o, i, j, lt, ea, eb⟩ := r
        exact ⟨o, i, j, lt, (Lineage.foundId hv).trans ea, (Lineage.foundId hw).trans eb⟩
      have dropped := ordered.sublist (List.dropWhile_sublist (·.completed))
      rw [cut] at dropped
      obtain ⟨g, a₁, a₂, lt, e₁, e₂⟩ := (List.pairwise_cons.mp dropped).1 t after
      have n₁ := Lineage.sameEdge (e₁.symm.trans edge)
      have n₂ := Lineage.sameEdge ((idz.symm.trans e₂).symm.trans edge')
      have same : k'.origin = k.origin := origin
      have h₁ := n₁.2
      have h₂ := n₂.2
      rw [same] at h₂
      omega

/-- The member of an open site is in no mode in which a strand waits. -/
theorem member_runs (b : Between c env J T L m n u os) (gx : u.strand? x.id = some x)
    (taken : Lineage.Taken u x.id k) (level : k.origin.length = L) :
    (∀ ids cells next, x.mode ≠ .joining ids cells next) ∧
      (∀ i dest ws next produced, x.mode ≠ .host i dest ws next produced) ∧
      ∀ a hd seen next, x.mode ≠ .atomic a hd seen next := by
  have member := b.state.member gx taken
  have sound := b.state.get gx
  refine ⟨fun ids cells next mode => ?_, fun i dest ws next produced mode => ?_, fun a hd seen next mode => ?_⟩
  · obtain ⟨_, _, facts⟩ := b.all u b.path.reaches
    rcases (SerialJoins.source facts b.live x.id x gx ids cells next mode).2 with ⟨_, free⟩ |
      ⟨site, occ, _, _, _, frames, _⟩
    · rw [member] at free
      cases free
    · have chosen := of_decide_eq_true (Bool.and_eq_true_iff.mp occ.2.2.2.2.2.2.1).2
      obtain ⟨fs, top⟩ := occ.2.2.2.2.1
      have origin : x.origin = site.frame.origin := by simp only [Strand.origin, frames.trans top]
      obtain ⟨i, eq⟩ := key_child b.all b.path.reaches b.live taken
      have len := Lineage.lengthLe sound.owner.under
      rw [eq, origin] at len
      simp only [List.length_append, List.length_cons, List.length_nil, level] at len
      omega
  · have free := (sound.host _ _ _ _ _ mode).2.2.2
    rw [member] at free
    cases free
  · have free := (sound.atomic _ _ _ _ mode).1
    rw [member] at free
    cases free

end

end Kernel.SerialAbove
